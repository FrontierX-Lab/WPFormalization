import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeodesicWaveSelection
import Papers.WP.Proof.Topology.PeriodicArcAvoidsThirdPoint

/-! Three consecutive actual crossings determine a genuine two-gap
corner and a complementary old-cuff arc that omits the middle contact. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Topology WP.V5.Stage1.PrimitiveTransport

variable {R : CofiniteSurfaceGroup}

private theorem periodic_embedded_short_uIcc {X : Type*} (f : ℝ → X) (P : ℝ) (hp : 0 < P)
    (hPer : Periodic f P) (hf : InjOn f (Ico 0 P)) (u v : ℝ) (hShort : |v - u| < P) :
    InjOn f (uIcc u v) := by
  intro s hs t ht he
  obtain ⟨j,hj⟩ := period_congruence_of_injOn f P hp hPer hf s t he
  have hDist := (Real.dist_le_of_mem_uIcc ht hs).trans_lt (show dist u v < P by
    rw [dist_comm,Real.dist_eq]; exact hShort)
  rw [Real.dist_eq,show t-s = (j : ℝ)*P by linarith,abs_mul,abs_of_pos hp] at hDist
  have hJ : |(j : ℝ)| < 1 := by
    by_contra! hj'
    nlinarith only [hDist,mul_nonneg (sub_nonneg.mpr hj') hp.le]
  have hInt : |j| < (1 : ℤ) := by exact_mod_cast hJ
  have hZero : j = 0 := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hInt
    omega
  simpa only [hZero,Int.cast_zero,zero_mul,add_zero] using hj.symm

local notation "π" => projection R.val

set_option maxHeartbeats 1200000 in
-- The finite actual time catalogue transfers the three excluded points and the intersection budget.
/-- The first two actual gaps of the target curve can be closed along a
simple old-cuff subarc disjoint from their entire open union, including
the middle crossing. Every other open rail hit belongs to the finite
original crossing catalogue with all three selected contacts removed. -/
theorem exists_actual_two_gap_surgery_arc
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (hThree : 3 ≤ actualCurveTraceIntersectionCount b a) :
    ∃ (s₀ s₁ s₂ u v : ℝ) (K : Finset (OrbitSurface R.val)),
      s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₀ + b.val.period ∧
      π (b.val.axis s₀) ∈ curveTrace a.val ∧
      π (b.val.axis s₁) ∈ curveTrace a.val ∧
      π (b.val.axis s₂) ∈ curveTrace a.val ∧
      (∀ s ∈ Ioo s₀ s₂, π (b.val.axis s) ∈ curveTrace a.val → s = s₁) ∧
      π (a.val.axis u) = π (b.val.axis s₂) ∧ π (a.val.axis v) = π (b.val.axis s₀) ∧
      0 < |v-u| ∧ |v-u| < a.val.period ∧
      Disjoint ((π ∘ b.val.axis) '' Ioo s₀ s₂) ((π ∘ a.val.axis) '' uIcc u v) ∧
      (∀ s ∈ uIoo u v, π (a.val.axis s) ∈ curveTrace b.val → π (a.val.axis s) ∈ K) ∧
      K.card + 3 = actualCurveTraceIntersectionCount b a := by
  classical
  let f := π ∘ a.val.axis
  let g := π ∘ b.val.axis
  have hNe : curveTrace b.val ≠ curveTrace a.val := by
    intro h
    simp [actualCurveTraceIntersectionCount,h] at hThree
  obtain ⟨S,hS,hCard⟩ := exists_actual_geodesic_intersection_times l b a hNe 0
  have hS₀ (t : ℝ) : t ∈ S ↔ t ∈ Ico 0 b.val.period ∧ g t ∈ curveTrace a.val := by
    simpa only [g,Function.comp_apply,zero_add] using hS t
  have hN : 3 ≤ S.card := hCard.symm ▸ hThree
  let p := S.orderEmbOfFin (rfl : S.card = S.card)
  let i₀ : Fin S.card := ⟨0,by omega⟩
  let i₁ : Fin S.card := ⟨1,by omega⟩
  let i₂ : Fin S.card := ⟨2,by omega⟩
  let s₀ := p i₀
  let s₁ := p i₁
  let s₂ := p i₂
  have h₀₁ : s₀ < s₁ := p.strictMono (show (0 : ℕ) < 1 by decide)
  have h₁₂ : s₁ < s₂ := p.strictMono (show (1 : ℕ) < 2 by decide)
  have hMem (i : Fin S.card) : p i ∈ S := S.orderEmbOfFin_mem rfl i
  have hs₀ := (hS₀ s₀).mp (hMem i₀)
  have hs₁ := (hS₀ s₁).mp (hMem i₁)
  have hs₂ := (hS₀ s₂).mp (hMem i₂)
  have hShort : s₂ < s₀ + b.val.period := hs₂.1.2.trans_le (le_add_of_nonneg_left hs₀.1.1)
  have hOnly (s : ℝ) (hs : s ∈ Ioo s₀ s₂) (hHit : g s ∈ curveTrace a.val) : s = s₁ := by
    have hs' : s ∈ S := (hS₀ _).mpr ⟨⟨hs₀.1.1.trans hs.1.le,hs.2.trans hs₂.1.2⟩,hHit⟩
    have hrange := S.range_orderEmbOfFin (rfl : S.card = S.card)
    obtain ⟨i,rfl⟩ := hrange.symm ▸ (show s ∈ (↑S : Set ℝ) from hs')
    have hlo : 0 < i.val := p.lt_iff_lt.mp hs.1
    have hhi : i.val < 2 := p.lt_iff_lt.mp hs.2
    exact congrArg p (Fin.ext (by change i.val = 1; omega))
  have hfPer : Periodic f a.val.period := by
    intro s
    change π (a.val.axis (s+a.val.period)) = π (a.val.axis s)
    rw [← a.val.translates]
    exact projection_smul R.val a.val.deck _
  have hgPer : Periodic g b.val.period := by
    intro s
    change π (b.val.axis (s+b.val.period)) = π (b.val.axis s)
    rw [← b.val.translates]
    exact projection_smul R.val b.val.deck _
  have hAt (x : OrbitSurface R.val) (hx : x ∈ curveTrace a.val) :
      ∃ t ∈ Ico 0 a.val.period, f t = x := by
    obtain ⟨_,⟨s,rfl⟩,h⟩ := hx
    let t := toIcoMod a.val.period_pos 0 s
    exact ⟨t,toIcoMod_mem_Ico' a.val.period_pos s,
      (hfPer.sub_zsmul_eq (toIcoDiv a.val.period_pos 0 s)).trans h⟩
  obtain ⟨v₀,hv₀,hStart⟩ := hAt _ hs₀.2
  obtain ⟨w,hw,hMiddle⟩ := hAt _ hs₁.2
  obtain ⟨u,hu,hEnd⟩ := hAt _ hs₂.2
  have hXY : g s₀ ≠ g s₁ := fun h => h₀₁.ne (b.property hs₀.1 hs₁.1 h)
  have hXZ : g s₀ ≠ g s₂ := fun h => (h₀₁.trans h₁₂).ne (b.property hs₀.1 hs₂.1 h)
  have hYZ : g s₁ ≠ g s₂ := fun h => h₁₂.ne (b.property hs₁.1 hs₂.1 h)
  obtain ⟨v,hV,hvDist,hvShort,hwAvoid⟩ := periodic_embedded_arc_can_avoid_third
    f a.val.period hfPer a.property u v₀ w hu hv₀ hw
    (fun h => hXZ ((hStart.symm.trans (congrArg f h.symm)).trans hEnd))
    (fun h => hYZ ((hMiddle.symm.trans (congrArg f h.symm)).trans hEnd))
    (fun h => hXY ((hStart.symm.trans (congrArg f h)).trans hMiddle))
  have hClose : f v = g s₀ := hV.trans hStart
  let J := S.image g
  let T : Finset (OrbitSurface R.val) := {g s₀,g s₁,g s₂}
  let K := J \ T
  have hTJ : T ⊆ J := by
    intro x hx
    rcases (show x = g s₀ ∨ x = g s₁ ∨ x = g s₂ by simpa [T] using hx) with rfl | rfl | rfl
    · exact Finset.mem_image_of_mem g (hMem i₀)
    · exact Finset.mem_image_of_mem g (hMem i₁)
    · exact Finset.mem_image_of_mem g (hMem i₂)
  have hJ' : ∀ x ∈ curveTrace b.val ∩ curveTrace a.val, x ∈ J := by
    intro x hx
    obtain ⟨_,⟨s,rfl⟩,h⟩ := hx.1
    let t := toIcoMod b.val.period_pos 0 s
    have he : g t = x := (hgPer.sub_zsmul_eq (toIcoDiv b.val.period_pos 0 s)).trans h
    exact Finset.mem_image.mpr ⟨t,(hS₀ _).mpr ⟨toIcoMod_mem_Ico' b.val.period_pos s,
      he.symm ▸ hx.2⟩,he⟩
  have hCardJ : J.card = S.card :=
    Finset.card_image_iff.mpr (fun x hx y hy he =>
      b.property ((hS₀ _).mp hx).1 ((hS₀ _).mp hy).1 he)
  have hCountT : T.card = 3 := by simp [T,hXY,hXZ,hYZ]
  have hCountK : K.card + 3 = actualCurveTraceIntersectionCount b a := by
    change (J \ T).card + 3 = _
    rw [← hCountT,Finset.card_sdiff_add_card_eq_card hTJ,hCardJ,hCard]
  refine ⟨s₀,s₁,s₂,u,v,K,h₀₁,h₁₂,hShort,hs₀.2,hs₁.2,hs₂.2,hOnly,
    hEnd,hClose,hvDist,hvShort,?_,?_,hCountK⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,ht,rfl⟩ hx
    have hT : g t ∈ curveTrace a.val := by
      obtain ⟨x,_,hx⟩ := hx
      exact ⟨a.val.axis x,mem_range_self x,hx⟩
    have he := hOnly t ht hT
    exact hwAvoid (hMiddle ▸ he ▸ hx)
  · intro t ht hHit
    have haTrace : f t ∈ curveTrace a.val := mem_image_of_mem _ (mem_range_self t)
    refine Finset.mem_sdiff.mpr ⟨hJ' _ ⟨hHit,haTrace⟩,?_⟩
    intro h
    change f t ∈ T at h
    have ht' : t ∈ uIcc u v := ⟨ht.1.le,ht.2.le⟩
    have hInj := periodic_embedded_short_uIcc f a.val.period a.val.period_pos hfPer a.property
      u v hvShort
    rcases (show f t = g s₀ ∨ f t = g s₁ ∨ f t = g s₂ by simpa [T] using h) with h | h | h
    · have he := hInj ht' right_mem_uIcc (h.trans hClose.symm)
      exact (right_notMem_uIoo (a := u) (b := v)) (he ▸ ht)
    · exact hwAvoid ⟨t,ht',h.trans hMiddle.symm⟩
    · have he := hInj ht' left_mem_uIcc (h.trans hEnd.symm)
      exact (left_notMem_uIoo (a := u) (b := v)) (he ▸ ht)

end WP.V5.BoundaryRelabelProposal
