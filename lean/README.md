# Jacobians of simple graphs of exponent dividing eight — Lean 4 formalization

This directory contains a complete formalization, in Lean 4 with Mathlib, of the paper
*Jacobians of simple graphs of exponent dividing eight* (`../paper/jacobian8.pdf`).

Every statement of the paper is proved from the definitions; there is no `sorry`, no added
axiom and no `native_decide`. The main theorems depend only on the three standard axioms of
Lean/Mathlib (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

All names are in the namespace `Jac8`.

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 (blocks of graphs with `8·Jac(G) = 0`) | `exponent_eight_iff` | `Jac8/Theorem.lean` |
| Theorem 1.1 for 2-connected graphs | `twoConn_killed8_iff` | `Jac8/Main.lean` |
| Theorem 1.1, direct sum over the blocks (Lemma 2.1) | `jac_direct_sum_blocks`, `K2_jac` | `Jac8/Theorem.lean` |
| Table 1 | `table_one` | `Jac8/Theorem.lean` |
| Theorem 1.2 (the groups `(ℤ/8)^h × (ℤ/4)^a × (ℤ/2)^u`) | `jacobian_groups` | `Jac8/Main.lean` |
| Corollary 1.3 (a), (b) | `not_realizable_four_two`, `realizable_two_h` | `Jac8/Main.lean` |
| Remark 8.2 (the example with Jacobian `(ℤ/2)^4 × ℤ/40`) | `graphT_twoConn`, `graphT_jac` | `Jac8/Remark.lean` |

The statements, as checked by Lean:

```lean
theorem exponent_eight_iff {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) :
    Killed8 G ↔ ∀ S : Set V, IsBlock G S →
      (Nonempty (G.induce S ≃g (⊤ : SimpleGraph (Fin 2))) ∨ InList (G.induce S))

theorem jac_direct_sum_blocks {V : Type u} [Fintype V] (G : SimpleGraph V) (hc : G.Connected) :
    Nonempty (Jac G ≃+ ((S : {S : Set V // IsBlock G S}) → JacOn G S.1))

theorem jacobian_groups (h a u : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ Nonempty (Jac G ≃+ grp h a u))
      ↔ (u ≤ 2 * h ∧ u + 1 ≠ 2 * h)
```

Here (see `Jac8/Defs.lean` and `Jac8/BlocksDefs.lean`):

* `Jac G` is the quotient of the integer vectors with coordinate sum zero by the image of the
  Laplacian of `G`;
* `Killed8 G` says that `8 • x = 0` for all `x : Jac G`;
* `IsBlock G S` says that `S` is a maximal set of at least two vertices that induces a connected
  subgraph without a cut vertex;
* `InList B` says that `B` is isomorphic to `C₄`, `C₈`, `K₈`, `D` (`graphD`), `F` (`graphF`) or a
  chain `Γ_m^e` (`chain m e`) with `m ≥ 2` and `e ≤ 2`;
* `grp h a u` is `(Fin h → ZMod 8) × (Fin a → ZMod 4) × (Fin u → ZMod 2)`;
* `u + 1 ≠ 2 * h` is the condition `u ≠ 2h − 1` written in the natural numbers.

## Building

Install [elan](https://github.com/leanprover/elan); the toolchain (`leanprover/lean4:v4.36.0`)
and Mathlib (`v4.36.0`) are fixed by `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```
lake exe cache get     # download the compiled Mathlib
lake build             # checks everything
```

With Mathlib in the cache the build takes a few minutes. The file `Jac8/Axioms.lean` prints
the axioms used by the main theorems. The formalization consists of 27 files with about 9,200
lines.

## How the files correspond to the paper

| Paper | Lean | File |
|---|---|---|
| Section 2: Laplacian, Jacobian, presentation | `lap`, `zeroSum`, `Jac`, `Jac.mk`, `Jac.equivOfKer`, `Jac.congr` | `Defs.lean`, `Basic.lean` |
| Lemma 2.1 (blocks) | `jac_wedge`, `cut_vertex_split`, `jac_blocks`, `jac_subsingleton` | `Wedge.lean`, `Blocks.lean` |
| Section 2.2 (profiles) | `grp_killed`, `grp_card`, `grp_profile_unique`, `grp_prod` | `Group.lean`, `Wedge.lean` |
| Lemma 2.2 (a) | `killed8_iff_pot8` | `Basic.lean` |
| Proposition 3.1 (`C_n`, `K_n`, `D`, `F`) | `cycle_jac`, `complete_jac`, `graphD_jac`, `graphF_jac` | `SmallJac.lean` |
| Proposition 3.2 (chains) | `chain_killed8`, `chain_jac_e0_even`, `chain_jac_e0_odd`, `chain_jac_e1`, `chain_jac_e2_even`, `chain_jac_e2_odd` | `ChainJac*.lean` |
| Section 4, standing notation | `Setup`, `Setup.N`, `Setup.U`, `Setup.d`, `Setup.f`, `Setup.M`, `Setup.p`, `Setup.c` | `Defs.lean` |
| Lemmas 4.1, 4.2 (potentials, degrees) | `Setup.potFacts` | `Potential.lean` |
| Lemmas 4.3, 4.4 (harmonic measure, conductances) | `Setup.harmFacts` | `Harmonic.lean` |
| Lemma 5.1 (shapes) | `Setup.lem51` | `Boundary1.lean` |
| Lemma 5.3 (a)–(d) | `Setup.lem53a`, `Setup.lem53b`, `Setup.lem53c`, `Setup.lem53d` | `Boundary2.lean`, `Boundary3.lean` |
| Lemma 5.2, equations (5.3), (5.4), Proposition 5.4 | `Setup.sec5Facts` | `Boundary2.lean`, `Boundary4.lean` |
| Lemma 6.1 (local structure at a vertex of degree 4) | `Setup.local4` | `DegFour.lean` |
| Proposition 6.2 (maximum degree 4 gives a chain) | `chain_of_local4` | `ChainStructure.lean` |
| Proposition 7.1 (`F`) | `Setup.iso_F` | `GraphF.lean` |
| Proposition 7.2 (`D`) | `Setup.iso_D` | `GraphD.lean` |
| Maximum degree 2 (cycles) | `cycle_of_maxdeg_two`, `cycle_killed8_dvd` | `Cycle.lean`, `SmallJac.lean` |
| Proof of Theorem 1.1 | `block_classification`, `inList_profile`, `killed8_iff_blocks` | `Main.lean`, `Blocks.lean` |
| Section 8, proof of Theorem 1.2 | `profile_induction`, `profile_necessary`, `profile_sufficient` | `Wedge.lean`, `Main.lean` |

## Notes on the formalization

* **Graphs.** Graphs are Mathlib's `SimpleGraph` on a `Fintype`. `chain m e` lives on
  `Fin m × Bool`; `graphD` and `graphF` are given by explicit edge lists on `Fin 10` and `Fin 8`.
  A graph is `TwoConn` if it has at least three vertices and any two vertices different from a
  third vertex `v` are joined by a walk that avoids `v`.
* **Blocks.** Blocks are described by their vertex sets (`IsBlock`). The decomposition of the
  Jacobian is proved by splitting a connected graph at a cut vertex (`cut_vertex_split`,
  `jac_wedge`) and induction on the number of vertices.
* **The matrices of Section 4.** The paper works with `H = 8 L_v⁻¹` and with the inverse of the
  boundary matrix. The formalization avoids matrix inverses: `Setup.f i` is the integer solution
  of `L f = 8 (e_i − e_v)` with `f(v) = 0`, the harmonic measure `Setup.p` is characterised by
  its defining equations, and the inverse of the boundary matrix enters through the identity
  `cond_identity` in `Setup.HarmFacts`. The statements exchanged between the files are collected
  in the structures `PotFacts`, `HarmFacts`, `Sec5Facts` and `Local4` in `Defs.lean`.
* **Jacobians of concrete graphs.** For `D`, `F` and the graph of Remark 8.2 the isomorphism
  type of the Jacobian is obtained from explicit integer matrices (a Smith normal form with its
  transformation matrices), whose defining identities Lean checks by evaluation
  (`SmallJac.jac_cert`). The script `scripts/cert.py` produced these matrices; it is not
  part of the proof.
* **Jacobians of the chains.** Lemma 2.2 (b), (c) is not used. The group in Table 1 is identified
  by an explicit surjection from the Jacobian onto it together with the bound
  `|Jac(Γ_m^e)| ≤ 2^(3m−4+e)` obtained from the presentation.
* **Theorem 1.2.** Necessity is proved for graphs on an arbitrary finite vertex type
  (`profile_necessary`); `jacobian_groups` states the equivalence with the realising graph on a
  type in `Type`.
