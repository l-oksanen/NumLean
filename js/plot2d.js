/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
// Two-dimensional plots (`Visualize.Plot2D`, kind `plot2d`), drawn as SVG in the colors of the
// editor's theme. This file is appended to `visualize.js` (see `NumLean/Meta/Visualize/JavaScript.lean`):
// it imports nothing, and every name it defines starts with `plot2d` or `Plot2D`.

const PLOT2D_PALETTE = [
  'var(--vscode-charts-blue, #1f77b4)',
  'var(--vscode-charts-orange, #ff7f0e)',
  'var(--vscode-charts-green, #2ca02c)',
  'var(--vscode-charts-red, #d62728)',
  'var(--vscode-charts-purple, #9467bd)',
  'var(--vscode-charts-yellow, #bcbd22)'
]
const PLOT2D_FONT_SIZE = 12
const PLOT2D_CHAR_WIDTH = 7
const PLOT2D_TICK = 5
const PLOT2D_MAX_COORD = 1e6

let plot2dNextId = 0

/** A JSON value as a number: the strings `"NaN"`, `"Infinity"` and `"-Infinity"` included. */
function plot2dNumber(v) {
  if (typeof v === 'number') return v
  if (typeof v === 'string') return Number(v)
  return NaN
}

/** Whether `v` can be drawn on an axis of scale `scale`. */
function plot2dDrawable(v, scale) {
  return Number.isFinite(v) && (scale !== 'log10' || v > 0)
}

/** The value `v` in the coordinates in which the axis is linear. */
function plot2dForward(v, scale) {
  return scale === 'log10' ? Math.log10(v) : v
}

function plot2dBackward(t, scale) {
  return scale === 'log10' ? Math.pow(10, t) : t
}

/** The limits `[lo, hi]` of an axis, in the coordinates in which it is linear. */
function plot2dLimits(values, scale, lim) {
  if (Array.isArray(lim) && lim.length === 2) {
    const lo = plot2dNumber(lim[0])
    const hi = plot2dNumber(lim[1])
    if (plot2dDrawable(lo, scale) && plot2dDrawable(hi, scale) && lo !== hi) {
      return [plot2dForward(Math.min(lo, hi), scale), plot2dForward(Math.max(lo, hi), scale)]
    }
  }
  let lo = Infinity
  let hi = -Infinity
  for (const v of values) {
    if (!plot2dDrawable(v, scale)) continue
    const t = plot2dForward(v, scale)
    if (t < lo) lo = t
    if (t > hi) hi = t
  }
  if (lo > hi) return scale === 'log10' ? [0, 1] : [0, 1]
  if (lo === hi) {
    const d = scale === 'log10' ? 0.5 : (Math.abs(lo) > 0 ? Math.abs(lo) * 0.1 : 1)
    return [lo - d, hi + d]
  }
  const pad = (hi - lo) * 0.05
  return [lo - pad, hi + pad]
}

/** A tick label for `v` on a linear axis whose ticks are `step` apart, with the sign `−`. */
function plot2dFormatLinear(v, step) {
  return plot2dFormatLinearAscii(v, step).replace(/^-/, '−').replace('e-', 'e−')
}

function plot2dFormatLinearAscii(v, step) {
  if (Math.abs(v) < step * 1e-9) v = 0
  const mag = Math.max(Math.abs(v), step)
  if (mag >= 1e6 || mag < 1e-4) {
    const digits = Math.max(0, Math.ceil(Math.log10(mag / step) - 1e-9))
    return v === 0 ? '0' : v.toExponential(Math.min(digits, 15)).replace('e+', 'e')
  }
  const decimals = Math.max(0, -Math.floor(Math.log10(step) + 1e-9))
  return v.toFixed(Math.min(decimals, 20))
}

const PLOT2D_SUPERSCRIPTS = { '-': '⁻', '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹' }

function plot2dPowerOfTen(k) {
  return '10' + String(k).split('').map(c => PLOT2D_SUPERSCRIPTS[c] || c).join('')
}

/** The step of 1, 2 or 5 times a power of ten that puts at most about `maxTicks` ticks in `span`. */
function plot2dNiceStep(span, maxTicks) {
  const raw = span / Math.max(1, maxTicks)
  const p = Math.pow(10, Math.floor(Math.log10(raw)))
  const f = raw / p
  return (f <= 1 ? 1 : f <= 2 ? 2 : f <= 5 ? 5 : 10) * p
}

function plot2dLinearTicks(lo, hi, maxTicks) {
  const step = plot2dNiceStep(hi - lo, maxTicks)
  const ticks = []
  for (let i = Math.ceil(lo / step - 1e-9); i * step <= hi + step * 1e-9; i++) {
    const v = i * step
    ticks.push({ t: v, label: plot2dFormatLinear(v, step) })
  }
  return ticks
}

/** The ticks of an axis whose limits are `[lo, hi]`, in the coordinates in which it is linear:
`{ major: [{ t, label }], minor: [t] }`. A logarithmic axis has its major ticks at powers of ten,
and the minor ones at their multiples by 2, …, 9 when it spans few decades. */
function plot2dTicks(lo, hi, scale, maxTicks) {
  if (scale !== 'log10') return { major: plot2dLinearTicks(lo, hi, maxTicks), minor: [] }
  const k0 = Math.ceil(lo - 1e-9)
  const k1 = Math.floor(hi + 1e-9)
  if (k1 - k0 < 1) {
    const ticks = plot2dLinearTicks(Math.pow(10, lo), Math.pow(10, hi), Math.max(2, maxTicks / 2))
    return { major: ticks.filter(x => x.t > 0).map(x => ({ t: Math.log10(x.t), label: x.label })), minor: [] }
  }
  const every = Math.max(1, Math.round(plot2dNiceStep(k1 - k0 + 1, maxTicks)))
  const major = []
  for (let k = k0; k <= k1; k++) {
    if (k % every === 0) major.push({ t: k, label: plot2dPowerOfTen(k) })
  }
  const minor = []
  if (every === 1 && k1 - k0 <= 8) {
    for (let k = Math.floor(lo); k <= Math.ceil(hi); k++) {
      for (let m = 2; m <= 9; m++) {
        const t = k + Math.log10(m)
        if (t >= lo && t <= hi) minor.push(t)
      }
    }
  }
  return { major, minor }
}

/** The part of the segment from `a` to `b` inside the box `[x0, x1] × [y0, y1]`, or `null`
(Liang–Barsky). */
function plot2dClip(a, b, x0, x1, y0, y1) {
  let t0 = 0
  let t1 = 1
  const dx = b[0] - a[0]
  const dy = b[1] - a[1]
  const edges = [[-dx, a[0] - x0], [dx, x1 - a[0]], [-dy, a[1] - y0], [dy, y1 - a[1]]]
  for (const [p, q] of edges) {
    if (p === 0) {
      if (q < 0) return null
    } else {
      const r = q / p
      if (p < 0) { if (r > t1) return null; if (r > t0) t0 = r }
      else { if (r < t0) return null; if (r < t1) t1 = r }
    }
  }
  return [[a[0] + t0 * dx, a[1] + t0 * dy], [a[0] + t1 * dx, a[1] + t1 * dy]]
}

function plot2dCoord(v) {
  return String(Math.round(v * 100) / 100)
}

/** The SVG path of a line through `pts` (pixel coordinates, `null` for a point that is not drawn),
clipped to the box: a point that is not drawn breaks the line. */
function plot2dLinePath(pts, box) {
  const [x0, x1, y0, y1] = box
  let d = ''
  let last = null
  for (let i = 0; i + 1 < pts.length; i++) {
    const a = pts[i]
    const b = pts[i + 1]
    if (!a || !b) { last = null; continue }
    const seg = plot2dClip(a, b, x0, x1, y0, y1)
    if (!seg) { last = null; continue }
    const [p, q] = seg
    if (!last || last[0] !== p[0] || last[1] !== p[1]) d += `M${plot2dCoord(p[0])},${plot2dCoord(p[1])}`
    d += `L${plot2dCoord(q[0])},${plot2dCoord(q[1])}`
    last = (q[0] === b[0] && q[1] === b[1]) ? q : null
  }
  return d
}

/** The geometry of a plot `item` drawn `width` pixels wide: everything the SVG needs, as data. */
function plot2dLayout(item, width) {
  const xscale = item.xscale === 'log10' ? 'log10' : 'linear'
  const yscale = item.yscale === 'log10' ? 'log10' : 'linear'
  const series = (Array.isArray(item.series) ? item.series : []).map((s, i) => {
    const xs = (Array.isArray(s.x) ? s.x : []).map(plot2dNumber)
    const ys = (Array.isArray(s.y) ? s.y : []).map(plot2dNumber)
    const n = Math.min(xs.length, ys.length)
    return {
      kind: s.kind === 'points' ? 'points' : 'lines',
      xs: xs.slice(0, n),
      ys: ys.slice(0, n),
      label: typeof s.label === 'string' ? s.label : null,
      color: typeof s.color === 'string' && s.color ? s.color : PLOT2D_PALETTE[i % PLOT2D_PALETTE.length],
      width: Math.max(0.5, plot2dNumber(s.width) || 2)
    }
  })
  const [xlo, xhi] = plot2dLimits(series.flatMap(s => s.xs), xscale, item.xlim)
  const [ylo, yhi] = plot2dLimits(series.flatMap(s => s.ys), yscale, item.ylim)
  const height = Math.round(Math.min(460, Math.max(200, width * 0.62)))

  const yTicks = plot2dTicks(ylo, yhi, yscale, Math.max(3, Math.floor(height / 50)))
  const yLabelChars = yTicks.major.reduce((m, t) => Math.max(m, t.label.length), 1)
  const top = item.title ? 30 : 12
  const left = (item.ylabel ? 22 : 4) + yLabelChars * PLOT2D_CHAR_WIDTH + PLOT2D_TICK + 6
  const right = 16
  const bottom = PLOT2D_TICK + PLOT2D_FONT_SIZE + 10 + (item.xlabel ? 20 : 0)
  const plotW = Math.max(40, width - left - right)
  const plotH = Math.max(40, height - top - bottom)
  const xTicks = plot2dTicks(xlo, xhi, xscale, Math.max(2, Math.floor(plotW / 80)))

  const px = t => left + (t - xlo) / (xhi - xlo) * plotW
  const py = t => top + plotH - (t - ylo) / (yhi - ylo) * plotH
  const toPixel = (x, y) => {
    if (!plot2dDrawable(x, xscale) || !plot2dDrawable(y, yscale)) return null
    const p = [px(plot2dForward(x, xscale)), py(plot2dForward(y, yscale))]
    return Number.isFinite(p[0]) && Number.isFinite(p[1]) ? p : null
  }
  const box = [left, left + plotW, top, top + plotH]
  const inside = p => p && p[0] >= box[0] - 0.5 && p[0] <= box[1] + 0.5 && p[1] >= box[2] - 0.5 && p[1] <= box[3] + 0.5
  const marks = series.map(s => {
    const pts = s.xs.map((x, i) => toPixel(x, s.ys[i]))
    if (s.kind === 'lines') return { ...s, path: plot2dLinePath(pts, box) }
    return { ...s, dots: pts.filter(inside).map(p => [Math.round(p[0] * 100) / 100, Math.round(p[1] * 100) / 100]) }
  })
  const visibleX = t => t >= xlo - 1e-9 * (xhi - xlo) && t <= xhi + 1e-9 * (xhi - xlo)
  const visibleY = t => t >= ylo - 1e-9 * (yhi - ylo) && t <= yhi + 1e-9 * (yhi - ylo)
  return {
    width, height, box, title: item.title || null, xlabel: item.xlabel || '', ylabel: item.ylabel || '',
    xTicks: { major: xTicks.major.filter(t => visibleX(t.t)).map(t => ({ ...t, p: px(t.t) })),
              minor: xTicks.minor.filter(visibleX).map(px) },
    yTicks: { major: yTicks.major.filter(t => visibleY(t.t)).map(t => ({ ...t, p: py(t.t) })),
              minor: yTicks.minor.filter(visibleY).map(py) },
    marks,
    legend: typeof item.legend === 'string' ? item.legend : null
  }
}

/** The legend box of the labeled marks, in the corner `corner` of `box`. */
function plot2dLegend(e, marks, corner, box) {
  const entries = marks.filter(m => m.label)
  if (!corner || entries.length === 0) return null
  const rowH = PLOT2D_FONT_SIZE + 8
  const sample = 26
  const w = 10 + sample + 8 + entries.reduce((m, s) => Math.max(m, s.label.length), 0) * PLOT2D_CHAR_WIDTH + 10
  const h = entries.length * rowH + 10
  const x = corner.endsWith('Left') ? box[0] + 8 : box[1] - 8 - w
  const y = corner.startsWith('bottom') ? box[3] - 8 - h : box[2] + 8
  return e('g', { className: 'plot2d-legend', transform: `translate(${x},${y})` },
    e('rect', { width: w, height: h, rx: 4, className: 'plot2d-legend-box' }),
    ...entries.map((m, i) => {
      const cy = 5 + i * rowH + rowH / 2
      const mark = m.kind === 'lines'
        ? e('line', { x1: 10, x2: 10 + sample, y1: cy, y2: cy, stroke: m.color, strokeWidth: m.width })
        : e('circle', { cx: 10 + sample / 2, cy, r: m.width / 2, fill: m.color })
      return e('g', { key: i }, mark,
        e('text', { x: 10 + sample + 8, y: cy, dominantBaseline: 'central' }, m.label))
    }))
}

/** The SVG of a plot `item` drawn `width` pixels wide; `id` makes its clip path unique. */
function plot2dSvg(e, item, width, id) {
  const L = plot2dLayout(item, width)
  const [x0, x1, y0, y1] = L.box
  const clip = `numlean-plot2d-clip-${id}`
  return e('svg', { className: 'plot2d-svg', width: L.width, height: L.height, viewBox: `0 0 ${L.width} ${L.height}` },
    e('defs', null, e('clipPath', { id: clip }, e('rect', { x: x0, y: y0, width: x1 - x0, height: y1 - y0 }))),
    e('g', { className: 'plot2d-grid' },
      ...L.xTicks.major.map((t, i) => e('line', { key: `gx${i}`, x1: t.p, x2: t.p, y1: y0, y2: y1 })),
      ...L.yTicks.major.map((t, i) => e('line', { key: `gy${i}`, x1: x0, x2: x1, y1: t.p, y2: t.p }))),
    e('g', { clipPath: `url(#${clip})` },
      ...L.marks.map((m, i) => m.kind === 'lines'
        ? e('path', { key: `m${i}`, d: m.path, fill: 'none', stroke: m.color, strokeWidth: m.width, strokeLinejoin: 'round', strokeLinecap: 'round' })
        : e('g', { key: `m${i}`, fill: m.color }, ...m.dots.map((p, j) => e('circle', { key: j, cx: p[0], cy: p[1], r: m.width / 2 }))))),
    e('rect', { className: 'plot2d-frame', x: x0, y: y0, width: x1 - x0, height: y1 - y0 }),
    e('g', { className: 'plot2d-ticks' },
      ...L.xTicks.major.map((t, i) => e('line', { key: `tx${i}`, x1: t.p, x2: t.p, y1: y1, y2: y1 + PLOT2D_TICK })),
      ...L.xTicks.minor.map((p, i) => e('line', { key: `nx${i}`, x1: p, x2: p, y1: y1, y2: y1 + PLOT2D_TICK / 2 })),
      ...L.yTicks.major.map((t, i) => e('line', { key: `ty${i}`, x1: x0 - PLOT2D_TICK, x2: x0, y1: t.p, y2: t.p })),
      ...L.yTicks.minor.map((p, i) => e('line', { key: `ny${i}`, x1: x0 - PLOT2D_TICK / 2, x2: x0, y1: p, y2: p }))),
    e('g', { className: 'plot2d-labels' },
      ...L.xTicks.major.map((t, i) => e('text', { key: `lx${i}`, x: t.p, y: y1 + PLOT2D_TICK + 3, textAnchor: 'middle', dominantBaseline: 'hanging' }, t.label)),
      ...L.yTicks.major.map((t, i) => e('text', { key: `ly${i}`, x: x0 - PLOT2D_TICK - 4, y: t.p, textAnchor: 'end', dominantBaseline: 'central' }, t.label))),
    L.title ? e('text', { className: 'plot2d-title', x: (x0 + x1) / 2, y: 8, textAnchor: 'middle', dominantBaseline: 'hanging' }, L.title) : null,
    L.xlabel ? e('text', { x: (x0 + x1) / 2, y: L.height - 4, textAnchor: 'middle' }, L.xlabel) : null,
    L.ylabel ? e('text', { x: 0, y: 0, textAnchor: 'middle', dominantBaseline: 'hanging', transform: `translate(4,${(y0 + y1) / 2}) rotate(-90)` }, L.ylabel) : null,
    plot2dLegend(e, L.marks, L.legend, L.box))
}

/** The styles of the plots and tables, in the colors of the editor's theme. A plot or a table at the
root of `#visualize` also gives the root those colors (`numlean-vis-editor`). */
const PLOT2D_STYLE = `
  .numlean-vis.numlean-vis-editor { background: transparent; border: none; padding: 0; color: var(--vscode-editor-foreground, inherit); }
  .numlean-editor-card { color: var(--vscode-editor-foreground, inherit); background: var(--vscode-editor-background, transparent);
    font-family: var(--vscode-font-family, ui-sans-serif, system-ui, sans-serif); border-radius: 6px; min-width: 0; overflow: hidden; }
  .numlean-plot2d { width: 100%; }
  .numlean-plot2d .plot2d-svg { display: block; font-size: ${PLOT2D_FONT_SIZE}px; fill: currentColor; }
  .numlean-plot2d .plot2d-svg text { fill: currentColor; stroke: none; }
  .numlean-plot2d .plot2d-svg .plot2d-title { font-weight: 600; font-size: ${PLOT2D_FONT_SIZE + 1}px; }
  .numlean-plot2d .plot2d-grid line { stroke: currentColor; stroke-opacity: .12; stroke-width: 1; }
  .numlean-plot2d .plot2d-ticks line { stroke: currentColor; stroke-opacity: .7; stroke-width: 1; }
  .numlean-plot2d .plot2d-frame { fill: none; stroke: currentColor; stroke-opacity: .7; stroke-width: 1; }
  .numlean-plot2d .plot2d-legend-box { fill: var(--vscode-editor-background, transparent); fill-opacity: .85; stroke: currentColor; stroke-opacity: .3; }
`

function Plot2DStyle() {
  return React.createElement('style', null, PLOT2D_STYLE)
}

function Plot2DCard({ item }) {
  const [ref, width] = useElementWidth()
  const [id] = React.useState(() => plot2dNextId++)
  return React.createElement('div', { ref, className: 'numlean-editor-card numlean-plot2d' },
    React.createElement(Plot2DStyle),
    plot2dSvg(React.createElement, item, Math.max(160, Math.floor(width)), id))
}
