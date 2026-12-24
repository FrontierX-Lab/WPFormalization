import Papers.WP.Proof.AlgebraicGeometry.ActualStableDiagonalPair

/-! Universal spans over a single base scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open MarkedParameter

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ U) (F G : StableMarkedCurveFamily S g n)

private abbrev X := overGround s F
private abbrev Y := overGround s G
variable {P : Over S} [IsLocallyNoetherian P.left]
    (e : (actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy P)

/-- Among spans with equal base maps both legs determine the arrow to
the universal comparison, over the actual universal parameter scheme. -/
def isDiagonalSpan {D : M g n} (a : D ⟶ X s F) (b : D ⟶ Y s G) : Prop :=
  a.baseMap = b.baseMap ∧ ∀ {Z : M g n} (x : Z ⟶ X s F) (y : Z ⟶ Y s G),
    x.baseMap = y.baseMap → ∃! m : Z ⟶ D, m ≫ a = x ∧ m ≫ b = y

private abbrev L (P : Over S) [IsLocallyNoetherian P.left] := (X s F).pullMap P.hom

private theorem right_leg :
    ∃ b : (X s F).pull P.hom ⟶ Y s G,
      b.baseMap = P.hom ∧ b.totalMap = diagonalRightMap F G e := by
  let v : cartesianStableFamily F P.hom ⟶ cartesianStableFamily G P.hom :=
    e.homEquiv (𝟙 P)
  let E := arrowEquiv (Y s G) ((X s F).pull P.hom) P.hom rfl
  let t := E.symm v
  have h : (E t).iso.hom ≫ pullback.fst G.prestable.projection P.hom = t.val.totalMap :=
    arrowEquiv_total (Y s G) ((X s F).pull P.hom) P.hom rfl t
  rw [show E t = v from E.apply_symm_apply _] at h
  exact ⟨t.val, t.property, h.symm⟩

variable {Z : M g n} (x : Z ⟶ X s F)

private theorem left_total (m : Z ⟶ (X s F).pull P.hom)
    (hm : m ≫ L s F P = x) :
    let f : Over.mk x.baseMap ⟶ P := Over.homMk m.baseMap (congrArg Arrow.baseMap hm)
    m.totalMap = x.square.isoPullback.hom ≫ restriction F.prestable.projection f := by
  intro f
  apply pullback.hom_ext
  · rw [Category.assoc, restriction_fst]
    exact (congrArg Arrow.totalMap hm).trans x.square.isoPullback_hom_fst.symm
  · rw [Category.assoc, restriction_snd, ← Category.assoc]
    exact m.square.w.trans (congrArg (· ≫ m.baseMap) x.square.isoPullback_hom_snd.symm)

include e in
/-- Every locally Noetherian representative of the original marked diagonal
gives a universal span with precisely the same base and projections. -/
theorem exists_diagonalSpan :
    ∃ b : (X s F).pull P.hom ⟶ Y s G, isDiagonalSpan s F G (L s F P) b := by
  obtain ⟨b, hb, hb'⟩ := right_leg s F G e
  refine ⟨b, hb.symm, ?_⟩
  intro W u v huv
  obtain ⟨f, hf, hu⟩ := uniqueDiagonalPoint s F G e u v huv
  obtain ⟨m, ⟨hm, hm'⟩, hmu⟩ := lift_unique u (L s F P) f.left (Over.w f)
  have he : m.totalMap = u.square.isoPullback.hom ≫ restriction F.prestable.projection f := by
    let k : Over.mk u.baseMap ⟶ P := Over.homMk m.baseMap (congrArg Arrow.baseMap hm')
    have hk : k = f := Over.OverMorphism.ext hm
    exact (left_total s F u m hm').trans (congrArg (fun l : Over.mk u.baseMap ⟶ P =>
      u.square.isoPullback.hom ≫ restriction F.prestable.projection l) hk)
  have hv : m ≫ b = v := by
    apply Arrow.ext
    · exact (congrArg (m.baseMap ≫ ·) hb).trans
        ((congrArg (· ≫ P.hom) hm).trans ((Over.w f).trans huv))
    · change m.totalMap ≫ b.totalMap = _
      rw [he, hb', Category.assoc]
      exact hf
  refine ⟨m, ⟨hm', hv⟩, ?_⟩
  rintro l ⟨hl, hl'⟩
  let k : Over.mk u.baseMap ⟶ P := Over.homMk l.baseMap (congrArg Arrow.baseMap hl)
  have hk : k = f := by
    apply hu
    dsimp only
    have ht : l.totalMap = u.square.isoPullback.hom ≫ restriction F.prestable.projection k :=
      left_total s F u l hl
    rw [← Category.assoc, ← ht, ← hb']
    exact congrArg Arrow.totalMap hl'
  exact hmu l ⟨congrArg (fun z : Over.mk u.baseMap ⟶ P => z.left) hk, hl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
