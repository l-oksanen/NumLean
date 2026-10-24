module

public import NumLean.Interfaces.Module.Lawful
@[expose] public section

/-!
There is no separate `ModuleOps` class: the computational operation for a module action is exactly
`SMul K X`. Lawfulness of that action is recorded in `LawfulModuleOps`.
-/
