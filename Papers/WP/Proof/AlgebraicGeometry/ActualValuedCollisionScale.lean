import Papers.WP.Proof.AlgebraicGeometry.ActualValuedSectionTransport

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

variable [IsDomain R] [ValuationRing R] {I : Type} [Finite I]
    {p : S ⟶ Spec (CommRingCat.of R)} {s : Spec (CommRingCat.of R) ⟶ S}
local notation "o" => IsLocalRing.closedPoint R

theorem scale_finite (x : I → R) (i : I) (hi : x i ≠ 0) :
    ∃ (j : I) (u : I → R), x j ≠ 0 ∧ u j = 1 ∧ ∀ k, x k = x j * u k := by
  let f := algebraMap R (FractionRing R)
  have hf := IsFractionRing.injective R (FractionRing R)
  obtain ⟨j, u, hj, hu, he⟩ := actualValuationColumn_normalize R (fun k => f (x k)) i
    (fun hz => hi (hf (hz.trans (map_zero f).symm)))
  refine ⟨j, u, fun hz => hj ((congrArg f hz).trans (map_zero f)), hu, fun k => hf ?_⟩
  rw [map_mul, mul_comm]
  exact (he k).symm

/-- The two distinguished lifts go to zero and one on the new component.
Every section having this same closed point lifts to a finite tail coordinate. -/
theorem collision_scale (t : I → (B ⟶ S)) (hs : ∀ k, t k ≫ p = 𝟙 _)
    (ht : Function.Injective t) (i j : I) (hij : i ≠ j) (he : t j o = t i o)
    (F : AxisChart p (t i)) :
    ∃ (d : R) (k : I) (r : I → R), d ≠ 0 ∧ ¬IsUnit d ∧
      t k o = t i o ∧ r i = 0 ∧ r k = 1 ∧
      ∀ l, t l o = t i o → ∃ y : B ⟶ F.src, y ≫ F.inc = t l ∧ y ≫ F.coord = value (d * r l) := by
  classical
  let J := {l // t l o = t i o}
  let a : J := ⟨i, rfl⟩
  let b : J := ⟨j, he⟩
  choose y x hy hx using fun l : J => F.collision (hs l.val) l.property
  have hz (l : J) : x l = 0 → l.val = i := by
    intro h
    have hh : y l = F.lift := (cancel_mono F.coord).mp (by rw [hx, h, F.zero])
    exact ht ((hy l).symm.trans (by rw [hh, F.fac]))
  have hi : x a = 0 := by
    have hy' : y a = F.lift := (cancel_mono F.inc).mp ((hy a).trans F.fac.symm)
    have hh := hx a
    rw [hy', F.zero] at hh
    have eq := congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
    exact eval_X.symm.trans ((DFunLike.congr_fun eq.symm X).trans eval_X)
  obtain ⟨k, u, hk, hu, hxu⟩ := scale_finite x b (fun h => hij (hz b h).symm)
  have hm : ¬IsUnit (x k) := by
    intro hd
    have hki : y k o = F.lift o := by
      apply F.inc.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hy, F.fac]
      exact k.property
    have hh := congrArg F.coord hki
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hx, F.zero] at hh
    exact value_apart _ _ (by rw [sub_zero]; exact hd) _ _ hh
  let r (l : I) := if h : t l o = t i o then u ⟨l, h⟩ else 0
  have hr (l : J) : r l.val = u l := dite_eq_left l.property
  have h₀ : u a = 0 := (mul_eq_zero.mp ((hxu a).symm.trans hi)).resolve_left hk
  refine ⟨x k, k.val, r, hk, hm, k.property, (hr a).trans h₀, (hr k).trans hu, ?_⟩
  intro l hl
  let w : J := ⟨l, hl⟩
  exact ⟨y w, hy w, (hx w).trans (congrArg value ((hxu w).trans
    (congrArg (x k * ·) (hr w).symm)))⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree
