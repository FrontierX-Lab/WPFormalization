import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFlagFN

/-! Uniqueness and equivariance of oriented boundary generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

theorem negative_unique {G : Subgroup SL(2, ℝ)} [IsCancelSMul G ℍ] {U : Set ℍ}
    {p : ℍ} {hp : p ∈ interior U} {j : BoundaryWall U} {u v : G}
    (hu : Negative p hp j u) (hv : Negative p hp j v) : u = v := by
  rcases runs_equal (negative_runs p hp j hu) (negative_runs p hp j hv) with h|h
  · exact h
  obtain ⟨x,hx,h₁⟩ := hu
  obtain ⟨y,hy,h₂⟩ := hv
  rw [h,← matrix_inv] at h₁
  have h₃ := h₂.inv.symm.trans h₁
  rw [diagonal_inv,neg_neg] at h₃
  have h₄ := h₃.applied (axis 0)
  rw [diagonal_axis,diagonal_axis] at h₄
  have he := isometry_axis.injective h₄
  linarith [hx.1,hy.1]

theorem negative_label (hA : Negative o ho A (δ a)) : labelled P a := by
  obtain ⟨x,hx,h⟩ := hA
  have he := wall_labelled ρ l o ho A hx h (by rw [abs_neg,abs_of_pos hx.1])
  rwa [MulEquiv.symm_apply_apply] at he

theorem runs_root (i : Fin n) (hi : 0 < L i) :
    Runs o ho (cuffWall ρ i hi) (δ (P.generator i)) := by
  have he := runs_cuff ρ l o ho i hi 1
  have hh : move hG 1 (cuffWall ρ i hi) = cuffWall ρ i hi := by
    apply Subtype.ext
    change (fun z : ℍ => (1 : SL(2,ℝ)) • z) '' _ = _
    simp
  rwa [hh, one_mul, inv_one, mul_one] at he

theorem root_runs_iff (i : Fin n) (hi : 0 < L i) :
    Runs o ho (cuffWall ρ i hi) (δ a) ↔ a = P.generator i ∨ a = (P.generator i)⁻¹ := by
  have hh := runs_root ρ l o ho i hi
  constructor
  · intro h
    have hn : ¬apart a (P.generator i) := fun e => (runs_apart ρ l o ho h hh).mpr e rfl
    unfold apart at hn
    tauto
  rintro (rfl|rfl)
  · exact hh
  rw [map_inv]
  exact runs_inv o ho _ hh

include hL in
theorem negative_conj (h : A ≠ B) (hA : Runs o ho A (δ a)) (hB : Negative o ho B (δ b))
    (d : Deck R.val) :
    Negative o ho (move hG (δ d) B) (δ (d * b * d⁻¹)) := by
  have hb := negative_label ρ l o ho hB
  have ha : labelled P a := by
    obtain ⟨x,hx,he⟩ := run_translation hA
    have hf := wall_labelled ρ l o ho A hx he rfl
    rwa [MulEquiv.symm_apply_apply] at hf
  have hr := negative_runs o ho _ hB
  have hne : move hG (δ d) A ≠ move hG (δ d) B := by
    intro he
    apply h
    rw [← move_inv hG (δ d) A, ← move_inv hG (δ d) B,he]
  rw [negative_iff ρ l o ho hne (runs_conj ρ l hL o ho ha hA d) (runs_conj ρ l hL o ho hb hr d)]
  simp only [map_mul,map_inv]
  exact (flag_moved ρ hL ha hb ((runs_apart ρ l o ho hA hr).mp h) (ρ.val.hom d)).mp
    ((negative_iff ρ l o ho h hA hr).mp hB)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
