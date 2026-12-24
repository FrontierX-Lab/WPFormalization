import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGateDrop
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDescentLaw

/-! A metric detour yields a strict drop when the grid spacing exceeds the budget. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open FiniteLabelledContour

open Boltzmann.Width.Flux

theorem covered_first_levels {V : Type} {n l m h s B : ℕ} (c : FiniteLabelledContour V n)
    (w : Option V) (z : ℤ) {a b d : Option V}
    (hl : firstLevel c.contour l a) (hm : firstLevel c.contour m b)
    (hh : firstLevel c.contour h d)
    (hu : z - s < -(l : ℤ)) (hd : m + B < l) (hd' : h + B < m)
    (hv : -(h : ℤ) < z + s) (hg : Gates c w z s B) :
    drops c.contour.successorGraph.dist w B b a ∨ drops c.contour.successorGraph.dist w B b d := by
  obtain ⟨i, rfl, hi, hi'⟩ := hl
  obtain ⟨j, rfl, hj, hj'⟩ := hm
  obtain ⟨k, rfl, hk, hk'⟩ := hh
  have h₁ : Landing c.contour 0 (-(l : ℤ)) i :=
    ⟨Nat.zero_le _, hi, fun u _ => hi' u⟩
  have h₂ : Landing c.contour 0 (-(m : ℤ)) j :=
    ⟨Nat.zero_le _, hj, fun u _ => hj' u⟩
  have h₃ : Landing c.contour 0 (-(h : ℤ)) k :=
    ⟨Nat.zero_le _, hk, fun u _ => hk' u⟩
  have h₄ := (label_lipschitz c (some (c.contour.corner j)) (some (c.contour.corner i))).1
  have h₅ := (label_lipschitz c (some (c.contour.corner j)) (some (c.contour.corner k))).2
  simp only [CyclicLabelledContour.pointedLabel, hi, hj, hk] at h₄ h₅
  rcases gate_drop (B := B) c w h₁ h₂ h₃ hu (by omega) (by omega) hv hg with he | he
  · dsimp only at he
    exact Or.inl ⟨by omega, he⟩
  dsimp only at he
  exact Or.inr ⟨by omega, he⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
