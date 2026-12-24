import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeExterior

/-! Holomorphic reparametrization acts on the actual trace by exterior pullback. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {u : U} {φ : U → V}

def pre (f : U →L[ℂ] V) : (V →L[ℂ] ℂ) →ₗ[ℂ] (U →L[ℂ] ℂ) where
  toFun k := k.comp f
  map_add' a b := by ext; rfl
  map_smul' c a := by ext; rfl

def restrict (f : U →L[ℂ] V) : Forms V →ₐ[ℂ] Forms U :=
  ExteriorAlgebra.map (pre f)

variable (h : AnalyticAt ℂ φ u)

def Gauge.pull (g : Gauge (φ u)) (h : AnalyticAt ℂ φ u) : Gauge u where
  frame t := g.frame (φ t)
  regular i j := (g.regular i j).comp h

local notation "ρ" => restrict (fderiv ℂ φ u)

theorem diff_pull (g : Gauge (φ u)) :
    (ρ).mapMatrix g.diff = (g.pull h).diff := by
  ext i j
  change ρ (ExteriorAlgebra.ι ℂ (fderiv ℂ (fun t => (g.frame t).val i j) (φ u))) =
    ExteriorAlgebra.ι ℂ (fderiv ℂ ((fun t => (g.frame t).val i j) ∘ φ) u)
  rw [restrict, ExteriorAlgebra.map_apply_ι,
    fderiv_comp u (g.regular i j).differentiableAt h.differentiableAt]
  rfl

theorem back_pull (g : Gauge (φ u)) :
    (ρ).mapMatrix g.back = (g.pull h).back := by
  ext i j
  exact (ρ).commutes ((g.frame (φ u)).inv i j)

theorem wedge_pull (l : List (Gauge (φ u))) :
    (ρ).mapMatrix (wedge l) = wedge (l.map fun g => g.pull h) := by
  induction l with
  | nil => simp [wedge]
  | cons g l ih => rw [List.map_cons,wedge,wedge,map_mul,diff_pull h,ih]

theorem undo_pull (l : List (Gauge (φ u))) :
    (ρ).mapMatrix (undo l) = undo (l.map fun g => g.pull h) := by
  induction l with
  | nil => simp [undo]
  | cons g l ih => rw [List.map_cons,undo,undo,map_mul,back_pull h,ih]

theorem cup_pull (l : List (Gauge (φ u))) :
    ρ (cup l) = cup (l.map fun g => g.pull h) := by
  have ht (a : Mat V) : ρ a.trace = ((ρ).mapMatrix a).trace := by
    simp only [Matrix.trace,Matrix.diag_apply,map_sum]
    rfl
  rw [cup,cup,ht,map_mul,wedge_pull h,undo_pull h]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
