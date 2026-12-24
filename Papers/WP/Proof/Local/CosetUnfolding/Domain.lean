import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.GroupTheory.Coset.Basic

/-! Actual left-coset induction of a fundamental domain. No geometric or
statistical conclusion is an input. The subgroup need not have finite index. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Function
open scoped Pointwise
namespace WP.V5.Local.CosetUnfolding
universe u v
variable {G : Type u} [Group G] (H : Subgroup G)

/-- Inverse representatives are required: the action is on the LEFT while
G/H consists of the cosets gH. -/
def inducedDomain {α : Type v} [MulAction G α] (s : Set α) : Set α :=
  ⋃ q : G ⧸ H, q.out⁻¹ • s

lemma inverse_rep_products_injective :
    Function.Injective (fun p : H × (G ⧸ H) => (p.1 : G) * p.2.out⁻¹) := by
  rintro ⟨a,q⟩ ⟨b,r⟩ he
  change (a : G)*q.out⁻¹ = (b : G)*r.out⁻¹ at he
  have hqr : q = r := by
    rw [← QuotientGroup.out_eq' q,← QuotientGroup.out_eq' r]
    apply QuotientGroup.eq.mpr
    have hx : q.out⁻¹*r.out = (a : G)⁻¹*b := by
      calc
        q.out⁻¹*r.out = (a : G)⁻¹*((a : G)*q.out⁻¹)*r.out := by group
        _ = (a : G)⁻¹*((b : G)*r.out⁻¹)*r.out := by rw [he]
        _ = (a : G)⁻¹*b := by group
    rw [hx]
    exact H.mul_mem (H.inv_mem a.property) b.property
  subst r
  have hab : a = b := Subtype.ext (mul_right_cancel he)
  exact Prod.ext hab rfl

variable {α : Type v} [MulAction G α] [MeasurableSpace α]
  [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
  [SMulInvariantMeasure G α μ] {s : Set α}

local instance instCountableQuotientSubgroup_wPFormalization : Countable (G ⧸ H) :=
  (QuotientGroup.mk_surjective (s := H)).countable

omit [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] in
lemma inducedDomain_aedisjoint (hs : IsFundamentalDomain G s μ) :
    Pairwise (AEDisjoint μ on fun a : H => a • inducedDomain H s) := by
  intro a b hab
  change AEDisjoint μ (a • inducedDomain H s) (b • inducedDomain H s)
  simp only [inducedDomain,smul_set_iUnion]
  apply AEDisjoint.iUnion_left_iff.mpr
  intro q
  apply AEDisjoint.iUnion_right_iff.mpr
  intro r
  have hne : (a : G)*q.out⁻¹ ≠ (b : G)*r.out⁻¹ := by
    intro he
    exact hab (congrArg Prod.fst (inverse_rep_products_injective H (a₁ := (a,q)) (a₂ := (b,r)) he))
  have hx := hs.aedisjoint hne
  change AEDisjoint μ (((a : G)*q.out⁻¹) • s) (((b : G)*r.out⁻¹) • s) at hx
  simpa only [Subgroup.smul_def,mul_smul] using hx

lemma inducedDomain_isFundamentalDomain (hs : IsFundamentalDomain G s μ) :
    IsFundamentalDomain H (inducedDomain H s) μ where
  nullMeasurableSet := .iUnion fun q => hs.nullMeasurableSet_smul q.out⁻¹
  ae_covers := hs.ae_covers.mono fun x ⟨g,hg⟩ => by
    let q : G ⧸ H := QuotientGroup.mk g
    have hmem : q.out⁻¹*g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    refine ⟨⟨q.out⁻¹*g,hmem⟩,mem_iUnion.mpr ⟨q,?_⟩⟩
    exact ⟨g • x,hg,by simp only [mul_smul,Subgroup.smul_def]⟩
  aedisjoint := inducedDomain_aedisjoint H hs

omit [Countable G] [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] in
lemma inverse_representative_aedisjoint (hs : IsFundamentalDomain G s μ) :
    Pairwise (AEDisjoint μ on fun q : G ⧸ H => q.out⁻¹ • s) := by
  intro q r hqr
  apply hs.aedisjoint
  intro he
  exact hqr ((QuotientGroup.out_eq' q).symm.trans ((congrArg QuotientGroup.mk (inv_injective he)).trans (QuotientGroup.out_eq' r)))

end WP.V5.Local.CosetUnfolding
