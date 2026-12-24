import Papers.WP.Proof.External.Classical.ActualMixedCartierFlagSlice

/-! Two actual inverse lines supply the whole integral pencil by iterated tensor product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

/-- Existence of local unit frames at every point. -/
def HasUnitFrames (L : W.Modules) : Prop :=
  ∀ x : W, ∃ U : W.Opens, x ∈ U ∧ Nonempty (L.over U ≅ (unit W).over U)

theorem hasUnitFrames_unit (W : Scheme.{0}) : HasUnitFrames (unit W) :=
  fun x => ⟨⊤, Opens.mem_top x, ⟨Iso.refl _⟩⟩

/-- Tensor products inherit the two frames on intersections. -/
theorem HasUnitFrames.tensor {L M : W.Modules} (hl : HasUnitFrames L) (hm : HasUnitFrames M) :
    HasUnitFrames ((lineStep L).obj M) := by
  intro x
  obtain ⟨U, hu, ⟨e⟩⟩ := hl x
  obtain ⟨V, hv, ⟨f⟩⟩ := hm x
  let a := actualOpenFrame_restrict (show U ⊓ V ≤ U from inf_le_left) e
  let b := actualOpenFrame_restrict (show U ⊓ V ≤ V from inf_le_right) f
  let c := overHomFrameIso W L (unit W) a
  exact ⟨U ⊓ V, ⟨hu, hv⟩, ⟨overHomFrameIso W (lineDual L) M c ≪≫ b⟩⟩

/-- The class attached to an inverse line is the first Chern class of
its dual. Tensor additivity is only used on actual line modules. -/
structure InverseLineClasses (J : CartierPairing A q) where
  classOf : W.Modules → A
  trivial : classOf (unit W) = 0
  tensor : ∀ {L M}, HasUnitFrames L → HasUnitFrames M →
    classOf ((lineStep L).obj M) = classOf L + classOf M
  restrict : ∀ {L}, HasUnitFrames L → J.represents L (classOf L)

variable {J : CartierPairing A q} (C : InverseLineClasses J) {L M : W.Modules}

theorem InverseLineClasses.power (hL : HasUnitFrames L) (hM : HasUnitFrames M) (n : ℕ) :
    HasUnitFrames ((powerStep L n).obj M) ∧
    C.classOf ((powerStep L n).obj M) = (n : ℝ) • C.classOf L + C.classOf M := by
  induction n generalizing M with
  | zero => exact ⟨hM, by simp only [powerStep, Functor.id_obj, Nat.cast_zero, zero_smul, zero_add]⟩
  | succ n ih =>
    obtain ⟨hf, hc⟩ := ih (hL.tensor hM)
    refine ⟨hf, ?_⟩
    change C.classOf ((powerStep L n).obj ((lineStep L).obj M)) = _
    rw [hc, C.tensor hL hM, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]

/-- These are genuine tensor products of the specified powers. -/
def pencilInverseLine (L M : W.Modules) (i j n : ℕ) : W.Modules :=
  (powerStep L (n * i)).obj ((powerStep M (n * j)).obj (unit W))

/-- The two original class identities alone determine the restrictions
of every integral pencil member, including either pure axis. -/
theorem InverseLineClasses.pencil (hL : HasUnitFrames L) (hM : HasUnitFrames M)
    {x y : A} (hl : C.classOf L = x) (hm : C.classOf M = y) (i j n : ℕ) :
    J.represents (pencilInverseLine L M i j n)
      ((n : ℝ) • ((i : ℝ) • x + (j : ℝ) • y)) := by
  obtain ⟨fm, em⟩ := C.power hM (hasUnitFrames_unit W) (n * j)
  obtain ⟨fl, el⟩ := C.power hL fm (n * i)
  have h : J.represents (pencilInverseLine L M i j n)
      (C.classOf (pencilInverseLine L M i j n)) := C.restrict fl
  unfold pencilInverseLine at h
  rw [el, em, C.trivial, add_zero, hl, hm, Nat.cast_mul, Nat.cast_mul,
    mul_smul, mul_smul, ← smul_add] at h
  exact @h

end WP.NefFoundations
