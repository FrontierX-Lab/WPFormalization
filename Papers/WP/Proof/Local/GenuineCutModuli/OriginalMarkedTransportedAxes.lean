import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedPeriodicCrossing
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives

/-! A geometric marking carrying primitive axial words acts on their
actual geodesic representatives, preserving simple disjointness. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

open Set Function Topology
open scoped Pointwise
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.ParabolicCut
open WP.Geometry.HyperbolicModel.Axial Classification Uniqueness
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicBoundary

/-- Two complete actual axial parametrizations for the same original
deck action have the same literal physical range. -/
theorem pslAxis_range_eq_of_deck_eq {Γ : SurfaceGroup} (a b : PSLAxis Γ)
    (h : a.deck = b.deck) : range a.axis = range b.axis := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a.deck : PSL2)
  have hHyp := (isAxial_mk_iff A).mp (hA.symm ▸ (show IsAxial (a.deck : PSL2) from
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩))
  have ha (t : ℝ) : A • a.axis t = a.axis (t+a.period) := by
    change (QuotientGroup.mk A : PSL2) • a.axis t = _
    rw [hA,a.translates]
  have hb (t : ℝ) : A • b.axis t = b.axis (t+b.period) := by
    change (QuotientGroup.mk A : PSL2) • b.axis t = _
    rw [hA,h,b.translates]
  exact (range_axis_eq A hHyp a.axis a.isometry a.period a.period_pos ha).trans
    (range_axis_eq A hHyp b.axis b.isometry b.period b.period_pos hb).symm

/-- The original physical lift shifted by a specified original deck word,
with either actual orientation of its primitive axis. -/
def signedTranslatedPSLAxis {Γ : SurfaceGroup} (a : PSLAxis Γ) (d : Deck Γ) (ε : Bool) : PSLAxis Γ := by
  let u := if ε then a.deck⁻¹ else a.deck
  let t : ℝ → ℝ := if ε then (fun x => -x) else id
  refine ⟨d*u*d⁻¹,fun x => (d : PSL2) • a.axis (t x),?_,a.period,a.period_pos,?_,?_⟩
  · have ht : Isometry t := by
      cases ε
      · exact isometry_id
      · exact isometry_neg
    exact (isometry_smul ℍ (d : PSL2)).comp (a.isometry.comp ht)
  · intro x
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
    apply congrArg ((d : PSL2) • ·)
    cases ε
    · exact a.translates x
    · change ((a.deck : PSL2)⁻¹) • a.axis (-x) = a.axis (-(x+a.period))
      apply (isometry_smul ℍ (a.deck : PSL2)).injective
      change (a.deck : PSL2) • ((a.deck : PSL2)⁻¹ • a.axis (-x)) =
        (a.deck : PSL2) • a.axis (-(x+a.period))
      rw [smul_inv_smul,a.translates]
      congr 1
      ring
  · intro p k hk he
    have hPow : (d⁻¹*p*d)^k = u := by
      calc
        _ = d⁻¹*p^k*d := by simpa only [inv_inv] using (conj_pow (i := k) (a := d⁻¹) (b := p))
        _ = _ := by rw [he]; group
    cases ε
    · exact a.primitive _ _ hk hPow
    · apply a.primitive (d⁻¹*p⁻¹*d) k hk
      have hG : d⁻¹*p⁻¹*d = (d⁻¹*p*d)⁻¹ := by group
      rw [hG,inv_pow,hPow]
      exact inv_inv _

/-- A prescribed orientation reversal leaves the same actual translated
geodesic line. -/
theorem signedTranslatedPSLAxis_range {Γ : SurfaceGroup} (a : PSLAxis Γ) (d : Deck Γ) (ε : Bool) :
    range (signedTranslatedPSLAxis a d ε).axis = (fun x : ℍ => (d : PSL2) • x) '' range a.axis := by
  cases ε
  · rw [← range_comp]
    rfl
  · ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨a.axis (-t),mem_range_self _,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      refine ⟨-t,?_⟩
      change (d : PSL2) • a.axis (-(-t)) = _
      rw [neg_neg]

/-- Equality of two actual primitive axes forces equality or inverse
of their original deck generators. -/
theorem primitivePSLAxis_deck_eq_or_inv_of_range_eq {Γ : SurfaceGroup} (a b : PSLAxis Γ)
    (h : range a.axis = range b.axis) : b.deck = a.deck ∨ b.deck = a.deck⁻¹ := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let L := orderedLiftedWall Γ cut 0 1
  have hL : L.val = range a.axis := by change (fun x : ℍ => (1 : PSL2) • x) '' range a.axis = _; simp
  have hAct : (fun x : ℍ => (b.deck : PSL2) • x) '' L.val = L.val := by
    rw [hL,h,← Set.range_comp]
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s+b.period,(b.translates s).symm⟩
    · rintro ⟨s,rfl⟩
      refine ⟨s-b.period,?_⟩
      change (b.deck : PSL2) • b.axis (s-b.period) = b.axis s
      rw [b.translates,sub_add_cancel]
  have hb : b.deck ∈ wallStabilizer Γ cut L :=
    (mem_wallStabilizer_iff_move Γ cut L b.deck).mpr (Subtype.ext hAct)
  have hStab := wallStabilizer_eq_primitive_zpowers Γ cut L 0 1 rfl
  simp only [one_mul,inv_one,mul_one,cut] at hStab
  rw [hStab] at hb
  obtain ⟨k,hk⟩ := hb
  exact eq_or_inv_of_primitive_zpow a.deck b.deck b.primitive k hk.symm

/-- The simple ordered multicurve in the target marked surface is the
family of genuine primitive geodesics of the transported original words. -/
theorem exists_geometrically_transported_simple_axes
    (Γ Λ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)
    (f : Deck Γ ≃* Deck Λ) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z)
    (hAx : ∀ i : Fin m, IsAxial (f (cut i).deck : PSL2)) :
    ∃ a : Fin m → PSLAxis Λ, (∀ i, (a i).deck = f (cut i).deck) ∧ IsSimpleCut Λ a := by
  have hSL (i : Fin m) : ∃ A : SL(2,ℝ), (QuotientGroup.mk A : PSL2) = (f (cut i).deck : PSL2) ∧
      2 < |Matrix.trace A.val| := by
    obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (f (cut i).deck : PSL2)
    exact ⟨A,hA,(isAxial_mk_iff A).mp (hA.symm ▸ hAx i)⟩
  choose A hA hHyp using hSL
  let a (i : Fin m) : PSLAxis Λ := by
    refine ⟨f (cut i).deck,hyperbolicAxis (A i) (hHyp i),isometry_hyperbolicAxis (A i) (hHyp i),
      translationLength (A i),translationLength_pos (A i) (hHyp i),?_,?_⟩
    · intro t
      rw [← hA i]
      exact hyperbolicAxis_translates (A i) (hHyp i) t
    · intro d k hk he
      apply (cut i).primitive (f.symm d) k hk
      simpa only [map_pow,f.symm_apply_apply] using congrArg f.symm he
  let G (i : Fin m) : C(ℝ,ℍ) := ⟨fun t => F ((cut i).axis (t*(cut i).period)),
    F.continuous.comp ((cut i).isometry.continuous.comp (continuous_id.mul continuous_const))⟩
  have hG (i : Fin m) (t : ℝ) : G i (t+1) = A i • G i t := by
    change F ((cut i).axis ((t+1)*(cut i).period)) = (QuotientGroup.mk (A i) : PSL2) • F ((cut i).axis (t*(cut i).period))
    rw [add_mul,one_mul,← (cut i).translates,hF,hA]
  have hStraight (i j : Fin m) (d : Deck Γ)
      (hne : orderedLiftedWall Γ cut i 1 ≠ orderedLiftedWall Γ cut j d) :
      Disjoint (range (a i).axis) ((fun z : ℍ => (f d : PSL2) • z) '' range (a j).axis) := by
    obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (f d : PSL2)
    have hAct (z : ℍ) : P • z = (f d : PSL2) • z := by
      change (QuotientGroup.mk P : PSL2) • z = _
      rw [hP]
    have hNot : range (a i).axis ≠ (fun z : ℍ => (f d : PSL2) • z) '' range (a j).axis := by
      intro he
      let q := signedTranslatedPSLAxis (a j) (f d) false
      have hRange := signedTranslatedPSLAxis_range (a j) (f d) false
      have hWord := primitivePSLAxis_deck_eq_or_inv_of_range_eq (a i) q (he.trans hRange.symm)
      have hSource : ∃ s : Bool, (signedTranslatedPSLAxis (cut j) d s).deck = (cut i).deck := by
        rcases hWord with h | h
        · refine ⟨false,f.injective ?_⟩
          change f (d*(cut j).deck*d⁻¹) = f (cut i).deck
          change f d * f (cut j).deck * (f d)⁻¹ = f (cut i).deck at h
          simpa only [map_mul,map_inv] using h
        · refine ⟨true,f.injective ?_⟩
          change f (d*(cut j).deck⁻¹*d⁻¹) = f (cut i).deck
          have he' : (f d*f (cut j).deck*(f d)⁻¹)⁻¹ = f (cut i).deck := by
            change q.deck⁻¹ = (a i).deck
            rw [h,inv_inv]
          simpa only [map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc] using he'
      obtain ⟨s,hs'⟩ := hSource
      apply hne
      apply Subtype.ext
      change (fun z : ℍ => (1 : Deck Γ) • z) '' range (cut i).axis = (fun z : ℍ => (d : PSL2) • z) '' range (cut j).axis
      simp only [one_smul,image_id']
      exact (pslAxis_range_eq_of_deck_eq (cut i) (signedTranslatedPSLAxis (cut j) d s) hs'.symm).trans
        (signedTranslatedPSLAxis_range (cut j) d s)
    have hOld := native_lifted_walls_disjoint Γ cut hs hne
    have hOrig : Disjoint (range (G i)) ((fun z : ℍ => P • z) '' range (G j)) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨s,rfl⟩ ⟨_,⟨t,rfl⟩,ht⟩
      change P • F ((cut j).axis (t*(cut j).period)) = F ((cut i).axis (s*(cut i).period)) at ht
      rw [hAct,← hF] at ht
      have h := F.injective ht
      exact Set.disjoint_left.mp hOld
        (show (cut i).axis (s*(cut i).period) ∈ (orderedLiftedWall Γ cut i 1).val from
          ⟨(cut i).axis (s*(cut i).period),mem_range_self _,by simp⟩)
        (show (cut i).axis (s*(cut i).period) ∈ (orderedLiftedWall Γ cut j d).val from
          ⟨_,mem_range_self _,h⟩)
    have hFns : (fun z : ℍ => P • z) = fun z : ℍ => (f d : PSL2) • z := funext hAct
    exact (show Disjoint (range (hyperbolicAxis (A i) (hHyp i)))
      ((fun z : ℍ => P • z) '' range (hyperbolicAxis (A j) (hHyp j))) from
        original_periodic_disjoint_straightened_axes (A i) (A j) P (hHyp i) (hHyp j) (G i) (G j)
          (hG i) (hG j) hOrig (by rw [hFns]; exact hNot)) |>.mono_right (by rw [hFns])
  refine ⟨a,fun _ => rfl,?_,?_⟩
  · intro i x hx y hy hEq
    obtain ⟨g,hg⟩ := (projection_eq_iff Λ ((a i).axis x) ((a i).axis y)).mp hEq
    let d := f.symm g
    have hgd : f d = g := f.apply_symm_apply g
    have he : orderedLiftedWall Γ cut i 1 = orderedLiftedWall Γ cut i d := by
      by_contra hn
      have hd := hStraight i i d hn
      exact Set.disjoint_left.mp hd (mem_range_self y) ⟨_,mem_range_self x,by rwa [hgd]⟩
    have hMem := (orderedLiftedWall_eq_same_label_iff Γ cut i d 1).mp he.symm
    simp only [inv_one,one_mul] at hMem
    obtain ⟨k,hk⟩ := hMem
    have hPower : (a i).deck ^ k = g := by simpa only [map_zpow,hgd] using congrArg f hk
    have hShift := psl_zpow_smul_axis ((a i).deck : PSL2) (a i).axis (a i).period (a i).translates k x
    have hXY : x + (k : ℝ)*(a i).period = y := (a i).isometry.injective (by
      rw [← hShift,← Subgroup.coe_zpow,hPower]
      exact hg)
    have hPeriod := (a i).period_pos
    rcases lt_trichotomy k 0 with hK | rfl | hK
    · have hK' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hK' hPeriod.le
      linarith only [hXY,hmul,hx.2,hy.1]
    · simpa using hXY
    · have hK' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hmul := mul_le_mul_of_nonneg_right hK' hPeriod.le
      linarith only [hXY,hmul,hx.1,hy.2]
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ ⟨_,⟨y,rfl⟩,hy⟩
    obtain ⟨g,hg⟩ := (projection_eq_iff Λ ((a j).axis y) ((a i).axis x)).mp hy
    let d := f.symm g
    have hgd : f d = g := f.apply_symm_apply g
    have he : orderedLiftedWall Γ cut i 1 ≠ orderedLiftedWall Γ cut j d :=
      fun he => hij (orderedLiftedWall_label_eq Γ cut hs he)
    exact Set.disjoint_left.mp (hStraight i j d he) (mem_range_self x) ⟨_,mem_range_self y,by rwa [hgd]⟩

end WP.V5.Local.CutTree
