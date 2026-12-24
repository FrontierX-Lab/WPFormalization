import Papers.WP.Proof.Local.IntrinsicFiber.LabeledExteriors
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelBandArea

/-! Finite-band areas at the literal formal boundary periods of the
same native complete group. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Pointwise

namespace WP.V5.Local.IntrinsicFiber

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.FunnelMover WP.V5.Local.FunnelConfinement
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.ConformalWitness.AnchoredHull

private theorem primitive_generator_cases {G : Type*} [Group G]
    (g d : G) (hd : d ≠ 1) (hprim : ∀ b : G, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ d)
    (h : d ∈ Subgroup.zpowers g) : d = g ∨ d = g⁻¹ := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
  cases n with
  | ofNat m =>
    have hpow : g ^ m = d := by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hn
    have hm : m < 2 := lt_of_not_ge fun h => hprim g m h hpow
    have hm0 : m ≠ 0 := by rintro rfl; exact hd (by simpa only [pow_zero] using hpow.symm)
    have hm1 : m = 1 := by omega
    exact Or.inl (by simpa only [hm1, pow_one] using hpow.symm)
  | negSucc m =>
    have hpow : g⁻¹ ^ (m + 1) = d := by
      simpa only [zpow_negSucc, inv_pow] using hn
    have hm : m + 1 < 2 := lt_of_not_ge fun h => hprim g⁻¹ (m + 1) h hpow
    have hm0 : m = 0 := by omega
    exact Or.inr (by simpa only [hm0, zero_add, pow_one] using hpow.symm)

variable (Γ : Representation.SurfaceGroup) (l : SL2Lift (Representation.Deck Γ))
  {k : ℕ} (β : BoundarySystem Γ k) (C : Set ℍ) (hCore : C = CoreCover.coreDomain Γ.val.group)
  (o : ℍ) (ho : o ∈ interior C)

local notation "K" => l.group
local notation "π" => OrbitSurface.projection K

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- The actual exterior band indexed by an original formal boundary has the
area of exactly that boundary's physical primitive period times sinh r. -/
theorem labeled_exterior_band_area (hInv : Invariant K C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (i : Fin k) (r : ℝ) :
    OrbitSurface.area K
      (labeledExterior Γ l β C hCore o ho i ∩ {q | infDist q (imageDomain K C) ≤ r}) =
        ENNReal.ofReal (β.lengths i * Real.sinh r) := by
  let I := labeledWall Γ β C hCore i
  let a := β.axis i
  let d : K := l.equivalence.symm a.deck
  have hD (t : ℝ) : (d : SL(2, ℝ)) • a.axis t = a.axis (t + a.period) := by
    rw [← lift_action (Representation.Deck Γ) l d (a.axis t)]
    simpa only [d, MulEquiv.apply_symm_apply] using a.translates t
  have hd : d ≠ 1 := by
    intro he
    have hh := hD 0
    rw [he, Subgroup.coe_one, one_smul, zero_add] at hh
    exact a.period_pos.ne' (a.isometry.injective hh).symm
  have hprim (b : K) (m : ℕ) (hm : 2 ≤ m) : b ^ m ≠ d := by
    intro he
    apply a.primitive (l.equivalence b) m hm
    rw [← map_pow, he]
    exact l.equivalence.apply_symm_apply a.deck
  let x := wallOutsidePoint C o ho I
  have hx := wallOutsidePoint_mem C o ho I
  have hxC : x ∉ C := Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho I) hx
  let F := connectedComponentIn (imageDomain K C)ᶜ (π x)
  let H := componentGroup K F x
  let W := connectedComponentIn (π ⁻¹' F) x
  have hF : labeledExterior Γ l β C hCore o ho i = F :=
    projected_wallOutside_eq_component K C hInv hc hconv o ho I x hx
  have hW : W = wallOutside C o ho I :=
    (actual_exterior_lift_component K C hInv x hxC).trans
      (complement_component_eq_wallOutside C hc hconv o ho I x hx)
  have hB := labeled_boundary_compact Γ l β C hCore hInv hc
  obtain ⟨g, hg, hH, _, hArea⟩ :=
    actual_core_exterior_band_area K C hInv hc hconv hgeo hB o ho x hxC
  change H = Subgroup.zpowers g at hH
  obtain ⟨J, hDJ, hLine⟩ := deck_image_wallOutside K C hInv hc hconv hgeo o ho I d
  have hPoint : d • a.axis 0 ∈ I.val := by
    change (d : SL(2, ℝ)) • a.axis 0 ∈ range a.axis
    rw [hD]
    exact mem_range_self _
  have hPoint' : d • a.axis 0 ∈ J.val :=
    hLine ▸ mem_image_of_mem _ (show a.axis 0 ∈ I.val from mem_range_self _)
  have hJ : J = I := by
    by_contra hn
    exact Set.disjoint_left.mp (boundaryWall_disjoint C hgeo J I hn) hPoint' hPoint
  have hStab : d ∈ MulAction.stabilizer K W := by
    change (fun y : ℍ => d • y) '' W = W
    rw [hW, hDJ, hJ]
  have hdH : (d : SL(2, ℝ)) ∈ H := Subgroup.mem_map.mpr ⟨d, hStab, rfl⟩
  have hgH : g ∈ H := hH.symm ▸ Subgroup.mem_zpowers g
  let g' : K := ⟨g, componentGroup_le K F x hgH⟩
  have hdPow : d ∈ Subgroup.zpowers g' := by
    rw [hH] at hdH
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hdH
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩
  have hLength : translationLength (d : SL(2, ℝ)) = β.lengths i :=
    (Uniqueness.period_eq_translationLength _ a.axis a.isometry a.period a.period_pos hD).symm
  have hLen : translationLength g = β.lengths i := by
    rcases primitive_generator_cases g' d hd hprim hdPow with h | h
    · simpa only [h] using hLength
    · simpa only [h, Subgroup.coe_inv, translationLength_inv] using hLength
  rw [hF]
  simpa only [hLen] using hArea r

end WP.V5.Local.IntrinsicFiber
