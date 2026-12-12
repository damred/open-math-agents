import Mathlib

/-!
# Locally Nonplanar graph

Source: https://mathoverflow.net/questions/322075
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post calls a 3-connected graph `G` locally nonplanar (at first: almost planar) if `G` has a
2-connected spanning subgraph `H` and a drawing in the plane in which `H` has no crossings and
all crossing edges are chords of faces of `H` (all crossings and crossing edges lie inside the
faces of `H`). Among its questions it asks: are there graphs which are not locally nonplanar?
`main` states that the answer is yes: some finite 3-connected graph is not locally nonplanar.
The other questions of the post (literature, other names, a description of the class) are not
formalized.

Conventions.
* Graphs are finite simple graphs. `IsKConnected k G`: `G` has more than `k` vertices, and
  deleting any set of fewer than `k` vertices leaves a connected graph. A spanning subgraph of
  `G` is a graph `H ≤ G` on the same vertex type.
* An embedding of `H` is described combinatorially by a rotation system: a permutation `rot` of
  the darts (oriented edges) of `H` that keeps the tail of each dart and runs through all darts
  leaving each vertex in one cycle (their cyclic order around the vertex). The faces are the
  cycles of the face permutation `(u, v) ↦ rot (v, u)`; each cycle is the boundary walk of one
  face. For a connected graph, the rotation systems with `F + V = E + 2` (Euler) are exactly
  the embeddings in the plane, up to homeomorphism (Heffter-Edmonds rotation principle; see
  Mohar and Thomassen, Graphs on Surfaces). A vertex lies on the boundary of a face when a
  dart of that boundary walk leaves it.
* Every crossing lies inside a face of `H`, so no edge of `G` crosses an edge of `H`. An edge of
  `G` outside `H` then misses the drawing of `H` except at its ends, so it lies inside one face
  of `H` and its two ends lie on the boundary of that face. Conversely, two vertices on the
  boundary of a common face can be joined by a chord drawn inside that face. So `G` is locally
  nonplanar exactly when some 2-connected spanning subgraph `H` has a plane rotation system in
  which the two ends of every edge of `G` outside `H` lie on the boundary of a common face. This
  holds whether only crossing edges or all edges outside `H` are required to be chords.
-/

namespace OMA.S_mo_322075

/-- `G` is `k`-connected: it has more than `k` vertices, and deleting any set of fewer than `k`
vertices leaves a connected graph. -/
def IsKConnected {V : Type} [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  k < Fintype.card V ∧ ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected

/-- A rotation system of `H`: a permutation of the darts of `H` that keeps the tail of each dart
and cycles through all darts leaving each vertex. -/
structure RotationSystem {V : Type} (H : SimpleGraph V) where
  rot : Equiv.Perm H.Dart
  fst_rot : ∀ d, (rot d).fst = d.fst
  sameCycle : ∀ d d' : H.Dart, d.fst = d'.fst → rot.SameCycle d d'

namespace RotationSystem

variable {V : Type} {H : SimpleGraph V} (ρ : RotationSystem H)

/-- The face permutation: the dart `(u, v)` is followed by the dart after `(v, u)` in the
rotation at `v`. Its cycles are the boundary walks of the faces. -/
def facePerm : Equiv.Perm H.Dart :=
  (Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive).trans ρ.rot

/-- The number of faces: the number of cycles of the face permutation, fixed points included. -/
noncomputable def numFaces : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm))

/-- The embedding is planar: Euler's formula `F + V = E + 2`. -/
def IsPlanar [Fintype V] : Prop :=
  ρ.numFaces + Fintype.card V = Nat.card H.edgeSet + 2

/-- `u` and `v` lie on the boundary of a common face. -/
def Cofacial (u v : V) : Prop :=
  ∃ d d' : H.Dart, d.fst = u ∧ d'.fst = v ∧ ρ.facePerm.SameCycle d d'

end RotationSystem

/-- `G` is locally nonplanar: some 2-connected spanning subgraph `H` has a plane embedding in
which every edge of `G` outside `H` joins two vertices on the boundary of a common face. -/
def LocallyNonplanar {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ IsKConnected 2 H ∧
    ∃ ρ : RotationSystem H, ρ.IsPlanar ∧
      ∀ u v, G.Adj u v → ¬ H.Adj u v → ρ.Cofacial u v

theorem main :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsKConnected 3 G ∧ ¬ LocallyNonplanar G := by
  sorry

end OMA.S_mo_322075
