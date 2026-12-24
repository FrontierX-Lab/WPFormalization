import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutStabilizerKernelHolonomy
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.DisjointTreeHolonomy

/-! The original primitive cuff periods add under composition and
determine the original relative marking modulo a single inner marking. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

open Function Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)

local notation "V" => Vertex Γ cut

/-- The based conjugation frames of two actual chamberwise inner markings
compose, and the exponents at each shared physical cuff add. -/
theorem original_cut_inner_frames_compose_periods
    (f g : MulAut (Deck Γ)) (q p : V → Deck Γ)
    (hf : ∀ v (d : Deck Γ), d • v = v → f d = q v*d*(q v)⁻¹)
    (hg : ∀ v (d : Deck Γ), d • v = v → g d = p v*d*(p v)⁻¹) :
    let S := fun v => f (p v)*q v
    (∀ v (d : Deck Γ), d • v = v → f (g d) = S v*d*(S v)⁻¹) ∧
    ∀ (v w : V) (d : Deck Γ) (m n : ℤ),
      d • v = v → (q v)⁻¹*q w = d^m → (p v)⁻¹*p w = d^n →
      (S v)⁻¹*S w = d^(m+n) := by
  dsimp only
  refine ⟨fun v d hv => ?_,fun v w d m n hv hq hp => ?_⟩
  · rw [hg v d hv,map_mul,map_mul,map_inv,hf v d hv]
    group
  · have hConj : (q v*d*(q v)⁻¹)^n = q v*d^n*(q v)⁻¹ :=
      (map_zpow (MulAut.conj (q v)) d n).symm
    calc
      _ = (q v)⁻¹*f ((p v)⁻¹*p w)*q w := by rw [map_mul,map_inv]; group
      _ = (q v)⁻¹*(q v*d*(q v)⁻¹)^n*q w := by rw [hp,map_zpow,hf v d hv]
      _ = d^n*((q v)⁻¹*q w) := by rw [hConj]; group
      _ = _ := by rw [hq,← zpow_add,add_comm n m]

/-- Matching all directed original cuff periods determines the entire
ambient deck equivalence up to a single inner marking. -/
theorem original_cut_inner_markings_conjugate_of_matching_periods
    (hS : IsSimpleCut Γ cut)
    (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ cut v))
    (f g : MulAut (Deck Γ)) (q p : V → Deck Γ)
    (hf : ∀ v (d : Deck Γ), d • v = v → f d = q v*d*(q v)⁻¹)
    (hg : ∀ v (d : Deck Γ), d • v = v → g d = p v*d*(p v)⁻¹)
    (hWeight : ∀ v w, (dualGraph Γ cut).Adj v w → (q v)⁻¹*q w = (p v)⁻¹*p w)
    (o : V) :
    ∃ a : Deck Γ, ∀ d, f d = a*g d*a⁻¹ := by
  let w₀ := fun (v u : V) => (q v)⁻¹*q u
  let w₁ := fun (v u : V) => (p v)⁻¹*p u
  let T := native_dualGraph_isTree Γ cut hS
  have hF := (original_cut_inner_marking_kernel_holonomy Γ cut hS hNoncyc f q hf o).2.2
  have hG := (original_cut_inner_marking_kernel_holonomy Γ cut hS hNoncyc g p hg o).2.2
  have hLeft (v u : V) (_ : (dualGraph Γ cut).Adj v u) : w₀ u v = (w₀ v u)⁻¹ := by
    dsimp only [w₀]
    group
  have hRight (v u : V) (_ : (dualGraph Γ cut).Adj v u) : w₁ u v = (w₁ v u)⁻¹ := by
    dsimp only [w₁]
    group
  refine ⟨q o*(p o)⁻¹,fun d => ?_⟩
  have hEq : (q o)⁻¹*f d*q o = (p o)⁻¹*g d*p o := by
    rw [hF d,hG d]
    congr 1
    have hC (v u : V) (h : (dualGraph Γ cut).Adj v u) :
        w₁ v u = (1 : Deck Γ)*w₀ v u*(1 : Deck Γ)⁻¹ := by
      simpa only [one_mul,inv_one,mul_one] using (hWeight v u h).symm
    have h := treePathProduct_change_weights T w₀ w₁ hLeft hRight (fun _ => 1) hC o (d • o)
    simpa only [one_mul,inv_one,mul_one] using h.symm
  calc
    f d = q o*((q o)⁻¹*f d*q o)*(q o)⁻¹ := by group
    _ = _ := by rw [hEq]; group

end WP.V5.Local.CutTree
