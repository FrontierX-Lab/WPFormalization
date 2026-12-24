import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeExterior

/-! A fixed list of transition functions can be evaluated at any nearby parameter.
At its original point this agrees with the exterior cup product of the gauges. -/

noncomputable section
set_option autoImplicit false
open Matrix Filter ExteriorAlgebra
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : V}

def fixedDiff (f : V → Group4) (y : V) : Mat V :=
  Matrix.of fun i j => ExteriorAlgebra.ι ℂ (fderiv ℂ (fun t => (f t).val i j) y)

def fixedBack (f : V → Group4) (y : V) : Mat V :=
  (algebraMap ℂ (Forms V)).mapMatrix (f y).inv

def fixedWedge : List (V → Group4) → V → Mat V
  | [], _ => 1
  | f :: l, y => fixedDiff f y * fixedWedge l y

def fixedUndo : List (V → Group4) → V → Mat V
  | [], _ => 1
  | f :: l, y => fixedUndo l y * fixedBack f y

def fixedCup (l : List (V → Group4)) (y : V) : Forms V :=
  (fixedWedge l y * fixedUndo l y).trace

private theorem fixed_degrees (l : List (V → Group4)) (y : V) (i j : Fin 4) :
    fixedWedge l y i j ∈ ⋀[ℂ]^l.length (V →L[ℂ] ℂ) ∧
    fixedUndo l y i j ∈ ⋀[ℂ]^0 (V →L[ℂ] ℂ) := by
  induction l generalizing i j with
  | nil => exact ⟨wedge_degree (u := y) [] i j, undo_degree (u := y) [] i j⟩
  | cons f l ih =>
    constructor
    · rw [fixedWedge, List.length_cons, Matrix.mul_apply, exteriorPower, pow_succ']
      exact Submodule.sum_mem _ fun k _ => Submodule.mul_mem_mul
        (show fixedDiff f y i k ∈ LinearMap.range (ExteriorAlgebra.ι ℂ) from ⟨_,rfl⟩)
        (ih k j).1
    rw [fixedUndo, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    have h : fixedBack f y k j ∈ (1 : Submodule ℂ (Forms V)) := Submodule.mem_one.mpr ⟨_,rfl⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (ih i k).2 h

theorem fixedCup_degree (l : List (V → Group4)) (y : V) :
    fixedCup l y ∈ ⋀[ℂ]^l.length (V →L[ℂ] ℂ) := by
  rw [fixedCup, Matrix.trace]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := Submodule.mul_mem_mul (fixed_degrees l y i j).1 (fixed_degrees l y j i).2
  simpa only [exteriorPower, pow_zero, mul_one] using h

def fixedNinth (l : List (V → Group4)) (hl : l.length = 9) (y : V) :
    ⋀[ℂ]^9 (V →L[ℂ] ℂ) :=
  ⟨fixedCup l y, by rw [← hl]; exact fixedCup_degree l y⟩

private theorem fixed_pair_congr {l : List (V → Group4)} {a : List (Gauge x)}
    (h : List.Forall₂ (fun f (g : Gauge x) => f =ᶠ[𝓝 x] g.frame) l a) :
    fixedWedge l x = wedge a ∧ fixedUndo l x = undo a := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons f g l a hf _ ih =>
    have hd : fixedDiff f x = g.diff := by
      ext i j
      have h : (fun t => (f t).val i j) =ᶠ[𝓝 x] (fun t => (g.frame t).val i j) := by
        filter_upwards [hf] with t ht
        rw [ht]
      simp only [fixedDiff, Gauge.diff, Matrix.of_apply, h.fderiv_eq]
    have hb : fixedBack f x = g.back := by rw [fixedBack, Gauge.back, hf.self_of_nhds]
    rw [fixedWedge, fixedUndo, wedge, undo, hd, hb, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem fixedNinth_eq_cup {l : List (V → Group4)} {a : List (Gauge x)}
    (hl : l.length = 9)
    (h : List.Forall₂ (fun f (g : Gauge x) => f =ᶠ[𝓝 x] g.frame) l a) :
    (fixedNinth l hl x).val = cup a := by
  obtain ⟨hw, hu⟩ := fixed_pair_congr h
  change fixedCup l x = cup a
  rw [fixedCup, cup, hw, hu]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
