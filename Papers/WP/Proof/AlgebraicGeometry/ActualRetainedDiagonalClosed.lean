import Papers.WP.Proof.AlgebraicGeometry.ActualClosedEqualizerOnLocalTests
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComparedImage

/-! The diagonal of the singly marked family lies in the unmarked
diagonal as the closed equality of the two retained images. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ U) (F G : StableMarkedCurveFamily S g 1)
    {A : M g 0} {B : M g 1}

private abbrev X := overGround s F
private abbrev Y := overGround s G
private abbrev R := forgetPoint h
private abbrev X' := (R h).obj (X s F)
private abbrev Y' := (R h).obj (Y s G)

variable (a : A ⟶ X' h s F) (b : A ⟶ Y' h s G) (c : B ⟶ X s F) (d : B ⟶ Y s G)
    (w : (R h).obj B ⟶ A)
    (hw : w ≫ a = (R h).map c) (hw' : w ≫ b = (R h).map d)
    (ha : isDiagonalSpan s (X' h s F).family (Y' h s G).family a b)
    (hc : isDiagonalSpan s F G c d)

private abbrev x := comparedImage h (X := X s F) (Y := Y s G) a b
private abbrev y := b.baseMap ≫ (forgetImage h).app (Y s G)

include hw hw' ha hc in
private theorem factor {T : Scheme.{0}} [IsLocallyNoetherian T] (u : T ⟶ A.base)
    (hu : u ≫ x h s F G a b = u ≫ y h s G b) :
    ∃! k : T ⟶ B.base, k ≫ w.baseMap = u := by
  let f := (X s F).pullMap (u ≫ a.baseMap)
  obtain ⟨m, ⟨hm, hm'⟩, _⟩ := lift_unique ((R h).map f) a u rfl
  have h₁ : m.baseMap ≫ x h s F G a b = m.baseMap ≫ y h s G b := by
    rw [hm]
    exact hu
  obtain ⟨v, hv⟩ := (comparedImage_iff h a b m f hm').mp h₁
  have hf : f.baseMap = v.baseMap := by
    have hf₁ : m.baseMap ≫ a.baseMap = f.baseMap := congrArg Arrow.baseMap hm'
    have hf₂ : v.baseMap = m.baseMap ≫ b.baseMap := congrArg Arrow.baseMap hv
    exact hf₁.symm.trans ((congrArg (m.baseMap ≫ ·) ha.1).trans hf₂.symm)
  obtain ⟨z, ⟨hz, hz'⟩, hz₁⟩ := hc.2 f v hf
  have hmw : (R h).map z ≫ w = m := by
    apply (ha.2 ((R h).map f) ((R h).map v) hf).unique _ ⟨hm', hv.symm⟩
    exact ⟨by rw [Category.assoc, hw, ← Functor.map_comp, hz],
      by rw [Category.assoc, hw', ← Functor.map_comp, hz']⟩
  refine ⟨z.baseMap, (congrArg Arrow.baseMap hmw).trans hm, ?_⟩
  intro k hk
  have hk₁ : k ≫ c.baseMap = f.baseMap := by
    have hwc : w.baseMap ≫ a.baseMap = c.baseMap := congrArg Arrow.baseMap hw
    exact (congrArg (k ≫ ·) hwc.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.baseMap) hk))
  obtain ⟨l, ⟨hl, hl'⟩, _⟩ := lift_unique f c k hk₁
  have hkm : (R h).map l ≫ w = m := by
    apply (lift_unique ((R h).map f) a u rfl).unique _ ⟨hm, hm'⟩
    exact ⟨(congrArg (· ≫ w.baseMap) hl).trans hk,
      by rw [Category.assoc, hw, ← Functor.map_comp, hl']⟩
  have hd : l ≫ d = v := by
    apply forgetPoint_map_injective h
    change (R h).map (l ≫ d) = (R h).map v
    rw [Functor.map_comp, ← hw', ← Category.assoc, hkm, hv]
  exact hl.symm.trans (congrArg Arrow.baseMap (hz₁ l ⟨hl', hd⟩))

include hw hw' ha hc in
/-- The equality is imposed on the image section in the stabilized family,
whether or not the contraction changes the marked component. -/
theorem retainedDiagonal_closed : IsClosedImmersion w.baseMap := by
  let q := (Y' h s G).family.prestable.projection
  let _ : IsProper q := (Y' h s G).family.prestable.proper
  have he : y h s G b ≫ q = b.baseMap :=
    (Category.assoc _ _ _).trans ((congrArg (b.baseMap ≫ ·)
      (forgetImage_section h (Y s G))).trans (Category.comp_id _))
  apply actualClosedEqualizer_of_localTests q w.baseMap (x h s F G a b) (y h s G b)
    ((comparedImage_over h (X := X s F) (Y := Y s G) a b).trans he.symm)
  · exact (comparedImage_iff h a b w c hw).mpr ⟨d, hw'.symm⟩
  · exact fun u hu => factor h s F G a b c d w hw hw' ha hc u hu

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
