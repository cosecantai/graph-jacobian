# graph-jacobian

Jacobians of simple graphs of exponent dividing eight.

A finite connected simple graph `G` satisfies `8·Jac(G) = 0` if and only if every block of `G`
is one of `K₂`, `C₄`, `C₈`, `K₈`, `D`, `F` or a chain `Γ_m^e` with `m ≥ 2` and `e ∈ {0, 1, 2}`.
Here `D` is `K₄` with every edge subdivided once, and `F` is `K₄` with two disjoint edges each
subdivided twice. The group `(ℤ/8)^h × (ℤ/4)^a × (ℤ/2)^u` is the Jacobian of a finite connected
simple graph if and only if `u ≤ 2h` and `u ≠ 2h − 1`.

This repository contains the paper and a Lean 4 (Mathlib) formalization of its results. The
directory [`lean/`](lean) is a self-contained Lean project.

| Result | Paper | Lean theorem |
|---|---|---|
| Theorem 1.1 | [`paper/jacobian8.pdf`](paper/jacobian8.pdf) | `exponent_eight_iff` in `lean/Jac8/Theorem.lean` |
| Theorem 1.2 | [`paper/jacobian8.pdf`](paper/jacobian8.pdf) | `jacobian_groups` in `lean/Jac8/Main.lean` |

The statements are

```lean
theorem exponent_eight_iff {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) :
    Killed8 G ↔ ∀ S : Set V, IsBlock G S →
      (Nonempty (G.induce S ≃g (⊤ : SimpleGraph (Fin 2))) ∨ InList (G.induce S))

theorem jacobian_groups (h a u : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ Nonempty (Jac G ≃+ grp h a u))
      ↔ (u ≤ 2 * h ∧ u + 1 ≠ 2 * h)
```

## Building

Install [elan](https://github.com/leanprover/elan), then in `lean/`:

```
lake exe cache get
lake build
```

The [`README.md`](lean/README.md) in `lean/` explains the definitions used in these statements
and describes the layout of the formalization.

## License

The code in `lean/` is licensed under the Apache License 2.0; see
[`LICENSE`](LICENSE). Copyright 2026 Coresource AI, Inc.

The paper (the `.tex` and `.pdf` files in `paper/`) is not covered by that license.
Copyright 2026 Coresource AI, Inc. All rights reserved.
