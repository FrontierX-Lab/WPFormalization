import Papers.WP.Proof.Local.BorderedSource.SliceSource
import Papers.WP.Proof.Local.CoreMarking.Boundary
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry
import Mathlib.GroupTheory.Finiteness

/-! Uninhabited NORMAL finite-type/core metric targets, with two elementary
range-representation reductions. No WP/tuple bound, integrability or desired
realization is made an input field; no inhabitant or ordinary leaf is added. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w
namespace WP.V5.SignedWPPointGap
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking
open WP.V5.Stage1

/-- Finite generation of the actual represented image is a pure range
calculation once the REFERENCE finite-type fact has been proved. This lemma
does not assert that the reference fact has already been constructed. -/
theorem markedImage_fg_of_reference {Q : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Q.val n) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L)
    (hfg : Q.val.val.group.FG) : (BorderedWP.markedImage rho).val.group.FG := by
  let : Group.FG (Deck Q.val) := (Group.fg_iff_subgroup_fg _).mpr hfg
  let : Group.FG rho.val.hom.range :=
    Group.fg_of_surjective rho.val.hom.rangeRestrict_surjective
  exact (Group.fg_iff_subgroup_fg rho.val.hom.range).mp inferInstance

/-- Noncyclicity likewise transfers by the ACTUAL faithful holonomy. -/
theorem markedImage_noncyclic_of_reference {Q : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Q.val n) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L)
    (hnc : ¬IsCyclic (Deck Q.val)) : ¬IsCyclic (Deck (BorderedWP.markedImage rho)) := by
  intro hcyc
  let : IsCyclic rho.val.hom.range := hcyc
  have hinj : Function.Injective rho.val.hom.rangeRestrict := by
    intro a b hab
    exact rho.property.faithful (congrArg Subtype.val hab)
  exact hnc (isCyclic_of_injective rho.val.hom.rangeRestrict hinj)

/-- Distinct reference peripheral labels remain distinct even as UNORIENTED
conjugacy classes in the SAME actual image group. Thus the missing boundary
calibration cannot be repaired by silently identifying different labels. -/
theorem peripheral_images_distinct {Q : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Q.val n) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L) (i j : Fin n) (hij : i≠j) :
    ¬∃ b : Deck (BorderedWP.markedImage rho),
      rho.val.hom (P.generator j)=(b : PSL2)*rho.val.hom (P.generator i)*(b : PSL2)⁻¹ ∨
      rho.val.hom (P.generator j)=(b : PSL2)*(rho.val.hom (P.generator i))⁻¹*(b : PSL2)⁻¹ := by
  rintro ⟨b,hb⟩
  have hm : (b : PSL2)∈rho.val.hom.range := b.property
  obtain ⟨c,hc⟩ := hm
  apply P.distinct i j hij
  refine ⟨c,?_⟩
  rcases hb with he | he
  · exact Or.inl (rho.property.faithful (by simpa only [map_mul,map_inv,hc] using he))
  · exact Or.inr (rho.property.faithful (by simpa only [map_mul,map_inv,hc] using he))

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)

/-- First exact missing NORMAL type. The actual reference has the complete
physical pants decomposition S.pants. No theorem inhabiting this target is
asserted here. In particular, a weak numerical genus label is not used. -/
def ReferenceFiniteTypeTarget : Prop :=
  S.reference.val.val.group.FG ∧ ¬IsCyclic (Deck S.reference.val)

local instance instIsCancelSMulSubtypePSL2MemSubgroupGroupValSubgroupStateIsSurfaceGroupUpperHalfPlane_wPV5SignedWPGap (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

/-- Exact remaining NORMAL metric/label calibration, not a bound on I_f.
Every actual mixed representation is retained. The ordinary FG core already
constructs the native quotient and its finite seam cut; this target supplies
ONLY reference finite type, topological area and the physical labelled
boundary catalogue. There is deliberately NO inhabitant, axiom or new record. -/
def LabelledCoreMetricTarget : Prop :=
  ∀ (L : Fin n → ℝ) (rho : BorderedWP.MarkedRepresentation S.referencePeripheral L),
    let Gamma:=BorderedWP.markedImage rho
    ∃ (hfg : Gamma.val.group.FG) (hnc : ¬IsCyclic (Deck Gamma)),
      ∀ l : SL2Lift Gamma.val.group,
        ((FGCore.coreSurface Gamma.val.group l hfg hnc).area univ).toReal=
          2*Real.pi*(2*(g : ℝ)+(n : ℝ)-2) ∧
        ∃ (beta : BoundarySystem Gamma (Fintype.card {i : Fin n // 0<L i}))
          (label : {i : Fin n // 0<L i} ≃ Fin (Fintype.card {i : Fin n // 0<L i})),
          ∀ i : {i : Fin n // 0<L i},
            beta.lengths (label i)=L i.val ∧
            ∃ b : Deck Gamma,
              ((beta.axis (label i)).deck : PSL2)=
                (b : PSL2)*rho.val.hom (S.referencePeripheral.generator i.val)*(b : PSL2)⁻¹ ∨
              ((beta.axis (label i)).deck : PSL2)=
                (b : PSL2)*(rho.val.hom (S.referencePeripheral.generator i.val))⁻¹*(b : PSL2)⁻¹

/-- The reference finite-type obligation, if subsequently proved, suffices
for all ACTUAL image groups. No new geometric or statistical fact is used. -/
theorem image_finite_type_of_reference (href : ReferenceFiniteTypeTarget S)
    (L : Fin n → ℝ) (rho : BorderedWP.MarkedRepresentation S.referencePeripheral L) :
    (BorderedWP.markedImage rho).val.group.FG ∧ ¬IsCyclic (Deck (BorderedWP.markedImage rho)) :=
  ⟨markedImage_fg_of_reference _ L rho href.1,markedImage_noncyclic_of_reference _ L rho href.2⟩

/-- A complete true boundary catalogue with the physical label lengths gives
exact perimeter, with each positive slot counted once and no cusp term. -/
theorem perimeter_eq_of_labelled_lengths {m k : ℕ} (Gamma : SurfaceGroup)
    (L : Fin m → ℝ) (hL : ∀ i, 0≤L i) (beta : BoundarySystem Gamma k)
    (label : {i : Fin m // 0<L i} ≃ Fin k)
    (hlen : ∀ i : {i : Fin m // 0<L i}, beta.lengths (label i)=L i.val) :
    (∑ i : Fin k, beta.lengths i)=∑ i : Fin m, L i := by
  calc
    (∑ i : Fin k, beta.lengths i) = ∑ i : {i : Fin m // 0<L i}, beta.lengths (label i) :=
      (Equiv.sum_comp label beta.lengths).symm
    _ = ∑ i : {i : Fin m // 0<L i}, L i.val := Finset.sum_congr rfl (fun i _ => hlen i)
    _ = ∑ i : Fin m, L i := by
      have hz : (∑ i : {i : Fin m // ¬0<L i}, L i.val)=0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact le_antisymm (le_of_not_gt i.property) (hL i.val)
      simpa only [hz,add_zero] using Fintype.sum_subtype_add_sum_subtype (fun i : Fin m => 0<L i) L
end WP.V5.SignedWPPointGap
