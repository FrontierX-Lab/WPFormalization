import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMcShane

/-! Each waist of a genuine active term is a positive original marked geodesic length. -/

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

open WP.Geometry.HyperbolicModel.Axial.Classification

def geodesic (x : ℝ) : Prop :=
  0 < x ∧ ∃ d : Deck R.val, d ≠ 1 ∧ physicalLength (ρ.val.hom d) = x

theorem signed_geodesic (hL : ∀ i, 0 < L i) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    {A : SL(2, ℝ)} (ha : aligned A)
    {g : l.group} (hg : same (matrix o ho i g) A) : geodesic ρ (traceLength A) := by
  let d := (δ).symm g
  have hd : δ d = g := (δ).apply_symm_apply _
  have hd' : d ≠ 1 := by
    intro e
    rw [e, map_one] at hd
    have hm : matrix o ho i g = 1 := by rw [← hd, matrix, Subgroup.coe_one, mul_one, inv_mul_cancel]
    have h := ha.2.2.1
    rw [hm] at hg
    rcases hg with h'|h'
    · rw [← h'] at h
      norm_num at h
    have he : A = -1 := by rw [h', neg_neg]
    rw [he] at h
    norm_num at h
  have he : (QuotientGroup.mk g.val : PSL2) = ρ.val.hom d := by
    rw [← hd, l.projects]
    let b : Deck Γ := ρ.val.hom.rangeRestrict d
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply b)
  have ht := trace_conjugate (g : SL(2, ℝ)) (wallFrame C o ho i)⁻¹
  rw [inv_inv] at ht
  have hu : traceLength A = traceLength g.val := by
    have ht' : traceLength (matrix o ho i g) = traceLength g.val := by
      rw [traceLength, traceLength, matrix, ht]
    rcases hg with h|h
    · rwa [h] at ht'
    rwa [h, traceLength_neg] at ht'
  rw [hu]
  have ha' := actual_axial hL ρ d hd'
  exact ⟨traceLength_pos g.val ((isAxial_mk_iff _).mp (he.symm ▸ ha')), d, hd',
    axial_read g.val he ha'⟩

theorem adjacent_geodesics (hL : ∀ i, 0 < L i) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) {x : ℝ} (hx : period o ho i l.group x)
    {A : SL(2, ℝ)} (ha : aligned A)
    {g : l.group} (hg : same (matrix o ho i g) A) :
    geodesic ρ (traceLength A) ∧ geodesic ρ (traceLength (slide A (-x))) := by
  obtain ⟨u, _, hu⟩ := shift_fix hG o ho i hx (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hu
  have hh := hg.mul hu
  rw [← matrix_mul] at hh
  exact ⟨signed_geodesic ρ l hL o ho i ha hg,
    signed_geodesic ρ l hL o ho i (slide_aligned ha _) hh⟩

end WP.Geometry.HyperbolicGaps.Normal
