import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceCap

/-! One finite catalogue of reference pants covers every relevant slice. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading

open WP.V5.Local.MarkedReference WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.WordMinimum WP.V5.Local.CoreEndsDictionary WP.External.HyperbolicPacking
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)

variable {J : Type} (S : Fixed) (D : J → S.Decomposition)

local notation "H" => S.Source.val
local notation "I" => Fin (pantsDimension S.g S.n)

def Catalogue : Prop :=
  ∀ (a : I → PSLAxis H), IsSimpleCut H a →
    ∃ (j : J) (k : S.G), ∀ i,
      k • referenceWordClass ((D j).axis i).deck = referenceWordClass (a i).deck

theorem catalogue_exists :
    ∃ (J : Type) (_ : Finite J) (D : J → S.Decomposition), Catalogue S D := by
  let l := classicalLift (Deck H) S.Source.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck H) S.Source.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck H) S.Source.val.property.2
  obtain ⟨R₃,P₃,D₃,_⟩ := exists_actual_reference_pants_with_cuff_lengths 0 3 (by decide)
    ⟨fun _ => 1,fun _ => zero_lt_one⟩ (fun _ => 0)
  exact exists_finite_original_reference_pants_catalogue_with_trinion
    S.Source S.P l (actualWPPants S.g S.n S.hs) S.M D₃

theorem locate (ρ : BorderedWP.MarkedRepresentation S.P S.L)
    (a : I → PSLAxis H) (j : J) (k : S.G)
    (hk : ∀ i, k • referenceWordClass ((D j).axis i).deck = referenceWordClass (a i).deck) :
    ∃ x : S.X, S.proj x = S.proj (BorderedWP.toMarkedClass ρ) ∧
      ∀ i, (read S D j x).val.1 i = physicalLength (ρ.val.hom (a i).deck) := by
  let _ : S.M.inner.Normal := S.M.inner_normal
  have hSurj : Surjective (mappingClassOf S.P S.M) := QuotientGroup.mk'_surjective S.M.inner
  obtain ⟨s,rfl⟩ := hSurj k
  let σ : BorderedWP.MarkedRepresentation S.P S.L :=
    ⟨BorderedWP.precompose S.P S.L s⁻¹ ρ,S.act.admissible s⁻¹ ρ⟩
  let x := BorderedWP.toMarkedClass σ
  refine ⟨x,((S.orbit _ x).mpr ⟨_,S.act.on_representatives s⁻¹ ρ⟩).symm,?_⟩
  intro i
  rw [read,(coords S D j).actualLength σ]
  change physicalLength (ρ.val.hom (s.val ((D j).axis i).deck)) = _
  have hm := hk i
  rw [markingClassOf_referenceWordClass,referenceWordClass_eq_iff] at hm
  obtain ⟨c,hc | hc⟩ := hm
  · rw [hc,map_mul,map_mul,map_inv,physicalLength_conjugate]
  rw [hc,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv]

theorem catalogue_cover (hc : Catalogue S D) (B : ℝ)
    (h : ∀ ρ : BorderedWP.MarkedRepresentation S.P S.L, ∃ a : I → PSLAxis H, IsSimpleCut H a ∧
      ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ B) :
    Covered S D B := by
  intro x
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  obtain ⟨a,ha,hb⟩ := h ρ
  obtain ⟨j,k,hk⟩ := hc a ha
  obtain ⟨y,hy,he⟩ := locate S D ρ a j k hk
  let U : Fixed := ⟨S.g,S.n,S.hs,0,fun _ => le_rfl⟩
  let F₀ := (Fixed.exists_chart (S := U) (D j)).some
  obtain ⟨z,hz,hl,ht⟩ := BorderedWP.exists_actual_bordered_representative_with_bounded_twists
    F₀ (BorderedWP.actualZeroSliceIdentification S.P) S.M U.act (coords S D j) S.act y
  obtain ⟨b,hb'⟩ := (S.orbit (BorderedWP.toMarkedClass ρ) z).mp (hy.symm.trans hz.symm)
  have hlen (i) : (read S D j y).val.1 i ≤ B := (he i).trans_le (hb i)
  refine ⟨j,b,?_⟩
  change read S D j (b • BorderedWP.toMarkedClass ρ) ∈ box S.g S.n B
  rw [hb']
  exact ⟨⟨fun i => ((read S D j z).property i).le,fun i => (ht i).1⟩,
    ⟨fun i => (congrFun hl i).trans_le (hlen i),fun i => (ht i).2.le.trans (hlen i)⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
