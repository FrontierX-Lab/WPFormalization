import Papers.WP.Proof.Local.JointCarrierTopology.Euler

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
namespace WP.V5.Stage1.JointTopology
open WP.External.HyperbolicPacking

def carrierType (B : BorderedGeometry.{u,v}) : ℕ×ℕ×ℕ:=(B.genus,B.cusps,B.boundaries)

/-- The actual genus/cusp/formal-slot box is fixed from AREA before any
source genus, cusp count, geometry or primitive tuple is chosen. -/
def typeBox (A : ℝ) : Finset (ℕ×ℕ×ℕ):=
  ((Finset.range (eulerCap A+3)) ×ˢ
    ((Finset.range (eulerCap A+3)) ×ˢ (Finset.range (eulerCap A+3)))).filter
      (fun t=>3≤2*t.1+t.2.1+t.2.2)

lemma carrierType_mem_typeBox (B : BorderedGeometry.{u,v}) (A : ℝ)
    (hArea : B.surface.area univ≤ENNReal.ofReal A) (hpos : 0<B.negativeEuler) :
    carrierType B∈typeBox A := by
  have hm:=negativeEuler_le_of_physical_area B A hArea
  have he:=B.euler_eq
  have ht:=complexity_le_of_negativeEuler_le B (eulerCap A) hm
  unfold typeBox carrierType
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩⟩,?_⟩ <;>
    dsimp only <;>omega

lemma typeBox_card_bound (A : ℝ) : (typeBox A).card≤(eulerCap A+3)^3 := by
  unfold typeBox
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product,Finset.card_product,Finset.card_range]
  exact le_of_eq (by ring)

/-- Explicit uniform finite-type budget once a genuine physical area bound
has been supplied. This does NOT assert that bound for a joint word graph. -/
theorem finite_types_from_physical_area (A : ℝ) :
    ∃ F : Finset (ℕ×ℕ×ℕ),F.card≤(eulerCap A+3)^3 ∧
      ∀ B : BorderedGeometry.{u,v},B.surface.area univ≤ENNReal.ofReal A→0<B.negativeEuler→
        carrierType B∈F :=
  ⟨typeBox A,typeBox_card_bound A,fun B hA hm=>carrierType_mem_typeBox B A hA hm⟩

end WP.V5.Stage1.JointTopology
