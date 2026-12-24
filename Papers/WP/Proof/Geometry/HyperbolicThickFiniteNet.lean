import Papers.WP.Proof.Geometry.HyperbolicThickClosed
import Papers.WP.Proof.Critical.PrimitiveCountNet
import Papers.WP.Proof.Geometry.PackingLocalArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Classical
open Set Metric MeasureTheory Finset
open WP.External.HyperbolicPacking
open WP.Critical.PrimitivePacking

namespace WP.External.HyperbolicPacking.QuotientSurface

/-- The actual area bound for a separated thick set uses only the now proved
embedded disk area and the original finite surface area, not a full packing
interface or an assumed finite short spectrum. -/
theorem thick_separated_card_bound_complete (S : QuotientSurface)
    (hc : S.domain = univ) (s : Finset S.Point)
    (ht : ∀ p ∈ s, Thick S p)
    (hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → epsilon / 2 ≤ dist p q) :
    (s.card : ℝ) * diskArea (epsilon / 4) ≤ (S.area univ).toReal := by
  have hd := separated_balls_disjoint s (epsilon / 4) (fun p hp q hq hne => by
    convert hsep p hp q hq hne using 1; ring)
  apply finite_packing_card_mul_le S.area s (fun p => Metric.ball p (epsilon / 4)) univ
    S.finite_area (fun _ _ => measurableSet_ball) hd (fun _ _ => subset_univ _) _
    (diskArea_pos (by have := epsilon_pos; positivity)).le
  intro p hp
  exact (S.embedded_disk_area hc p (ht p hp) _ (by have := epsilon_pos; positivity)
    (by linarith [epsilon_pos])).ge

/-- A finite net in the entire original thick set of a complete finite-area
surface, without a PrimitiveGeometry or PackingClassics input. -/
theorem thick_finite_net_complete (S : QuotientSurface) (hc : S.domain = univ) :
    ∃ s : Finset S.Point, (∀ p ∈ s, Thick S p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → epsilon / 2 ≤ dist p q) ∧
      s.card ≤ Nat.ceil ((S.area univ).toReal / diskArea (epsilon / 4)) ∧
      ∀ p, Thick S p → ∃ q ∈ s, dist p q < epsilon / 2 := by
  apply finite_net_of_separated_card_bound (fun p => Thick S p) _
    (by have := epsilon_pos; positivity)
  intro s ht hs
  have hp := S.thick_separated_card_bound_complete hc s ht hs
  have harea := diskArea_pos (show 0 < epsilon / 4 by have := epsilon_pos; positivity)
  have hdiv : (s.card : ℝ) ≤ (S.area univ).toReal / diskArea (epsilon / 4) :=
    (le_div_iff₀ harea).mpr hp
  exact_mod_cast hdiv.trans (Nat.le_ceil _)

end WP.External.HyperbolicPacking.QuotientSurface

namespace WP.Geometry.HyperbolicModel.ActualSurface

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The actual whole thick set is bounded by the proved finite area net.
No compactness of the ambient, possibly cusped surface is assumed. -/
theorem isBounded_thick : Bornology.IsBounded
    {p : OrbitSurface Γ | Thick (quotientSurface Γ hf) p} := by
  obtain ⟨s, _, _, _, hcover⟩ := (quotientSurface Γ hf).thick_finite_net_complete rfl
  let center := OrbitSurface.projection Γ UpperHalfPlane.I
  obtain ⟨R, hR⟩ := s.finite_toSet.isBounded.subset_closedBall center
  apply (Metric.isBounded_iff_subset_closedBall center).mpr
  refine ⟨R + epsilon / 2, ?_⟩
  intro p hp
  obtain ⟨q, hq, hpq⟩ := hcover p hp
  change @dist (OrbitSurface Γ) _ p q < epsilon / 2 at hpq
  have hqc : dist q center ≤ R := hR hq
  change dist p center ≤ R + epsilon / 2
  calc
    dist p center ≤ dist p q + dist q center := dist_triangle p q center
    _ ≤ epsilon / 2 + R := add_le_add hpq.le hqc
    _ = R + epsilon / 2 := add_comm _ _

/-- The original Thick subset of the same actual complete finite-area
quotient is compact. Closedness is proved via actual deck displacements;
boundedness comes from actual area packing, and properness is the existing
actual quotient metric theorem. -/
theorem isCompact_thick : IsCompact {p : OrbitSurface Γ | Thick (quotientSurface Γ hf) p} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_thick Γ hf) (isBounded_thick Γ hf)

/-- There are finitely many actual bounded-length primitive classes whose
geodesic traces meet the original thick set, even for a noncompact ambient
finite-area surface. -/
theorem finite_short_classes_meeting_thick (L : ℝ) :
    Set.Finite {c : PrimitiveAxisBridge.Classes.Primitive Γ |
      PrimitiveAxisBridge.Classes.length Γ c ≤ L ∧
      (PrimitiveAxisBridge.Classes.trace Γ c ∩
        {p : OrbitSurface Γ | Thick (quotientSurface Γ hf) p}).Nonempty} :=
  FreeLoops.finite_short_classes_meeting_compact Γ _ (isCompact_thick Γ hf) L

/-- The actual finite bounded-length collection meeting the thick part. -/
def shortClassesMeetingThick (L : ℝ) : Finset (PrimitiveAxisBridge.Classes.Primitive Γ) :=
  (finite_short_classes_meeting_thick Γ hf L).toFinset

theorem mem_shortClassesMeetingThick (L : ℝ) (c : PrimitiveAxisBridge.Classes.Primitive Γ) :
    c ∈ shortClassesMeetingThick Γ hf L ↔
      PrimitiveAxisBridge.Classes.length Γ c ≤ L ∧
      (PrimitiveAxisBridge.Classes.trace Γ c ∩
        {p : OrbitSurface Γ | Thick (quotientSurface Γ hf) p}).Nonempty :=
  Set.Finite.mem_toFinset _

end WP.Geometry.HyperbolicModel.ActualSurface
