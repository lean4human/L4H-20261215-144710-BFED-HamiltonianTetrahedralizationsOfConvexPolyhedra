import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Set.Card

abbrev ToppVertex := Fin 3 → ℝ

def toppTet (V S : Set ToppVertex) : Prop :=
  S ⊆ V ∧ S.ncard = 4 ∧ AffineIndependent ℝ (fun p : S => (p : ToppVertex))

def toppPolytopeVertices (V : Set ToppVertex) : Prop :=
  V.Finite ∧ (∀ p ∈ V, p ∉ convexHull ℝ (V \ {p})) ∧
    ∃ S, toppTet V S

def toppPartition (V : Set ToppVertex) (T : Set (Set ToppVertex)) : Prop :=
  (∀ S ∈ T, toppTet V S) ∧
  (∀ p ∈ V, ∃ S ∈ T, p ∈ S) ∧
  (∀ p ∈ convexHull ℝ V, ∃ S ∈ T, p ∈ convexHull ℝ S) ∧
  (∀ S ∈ T, ∀ U ∈ T, convexHull ℝ S ∩ convexHull ℝ U = convexHull ℝ (S ∩ U))

def toppDualPath (T : Set (Set ToppVertex)) : Prop :=
  ∃ (m : ℕ) (f : ℕ → Set ToppVertex),
    0 < m ∧ (∀ S, S ∈ T ↔ ∃ i < m, f i = S) ∧
    (∀ i j : ℕ, i < j → j < m → f i ≠ f j) ∧
    (∀ i : ℕ, i + 1 < m → (f i ∩ f (i + 1)).ncard = 3)

def wishpool_target_prop : Prop :=
  ∀ V : Set ToppVertex, toppPolytopeVertices V →
    ∃ T, toppPartition V T ∧ toppDualPath T
