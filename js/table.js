/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
// Tables (`Visualize.Table`, kind `table`), in the colors of the editor's theme. This file is appended to
// `visualize.js` after `plot2d.js` (see `NumLean/Meta/Visualize/JavaScript.lean`): it imports nothing,
// and every name it defines starts with `table` or `Table`.

const TABLE_STYLE = `
  .numlean-table { overflow-x: auto; padding: 2px 0; }
  .numlean-table table { border-collapse: collapse; font-family: var(--vscode-editor-font-family, ui-monospace, monospace);
    font-variant-numeric: tabular-nums; font-size: var(--vscode-editor-font-size, 13px); }
  .numlean-table caption { caption-side: top; text-align: left; padding: 0 10px 4px; font-family: var(--vscode-font-family, sans-serif); font-weight: 600; }
  .numlean-table th, .numlean-table td { padding: 2px 10px; white-space: pre; }
  .numlean-table th { font-weight: 600; border-bottom: 1px solid currentColor; }
  .numlean-table tbody tr:nth-child(even) { background: color-mix(in srgb, currentColor 6%, transparent); }
`

function tableAlign(a) {
  return a === 'left' || a === 'center' ? a : 'right'
}

/** The table `item` as a React element, built with `e` (`React.createElement`). */
function tableElement(e, item) {
  const header = Array.isArray(item.header) ? item.header.map(String) : []
  const align = header.map((_, j) => tableAlign(Array.isArray(item.align) ? item.align[j] : null))
  const rows = Array.isArray(item.cells) ? item.cells : []
  return e('table', null,
    typeof item.caption === 'string' ? e('caption', null, item.caption) : null,
    e('thead', null, e('tr', null, ...header.map((h, j) => e('th', { key: j, style: { textAlign: align[j] } }, h)))),
    e('tbody', null, ...rows.map((row, i) => e('tr', { key: i },
      ...header.map((_, j) => e('td', { key: j, style: { textAlign: align[j] } },
        Array.isArray(row) && row[j] != null ? String(row[j]) : ''))))))
}

function TableCard({ item }) {
  return React.createElement('div', { className: 'numlean-editor-card numlean-table' },
    React.createElement('style', null, PLOT2D_STYLE + TABLE_STYLE),
    tableElement(React.createElement, item))
}
