import Papers.WP.Proof.External.Classical.ActualCartierEquationsOfFramedIdeal
import Papers.WP.Proof.External.Classical.ActualCartierFlagCommonScale

/-! An actual mixed pencil flag computes the three neighboring mixed integrals. -/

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

/-- The geometric flag, independent of the chosen functional and its
normalization. The last two curves come from the same two original lines. -/
def MixedCartierFlagSlice (q : W ⟶ Spec (CommRingCat.of K))
    (D E : W.Modules) (m n : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (t : T ⟶ W) (X Y Z : SurfacePointCut (t ≫ q)),
    TwoLineFlag D E m n t ∧ IsIntegral T ∧
  ∃ (L M : T.Modules) (ι κ : Type) (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))
    (U V : Scheme.{0}) (a : U ⟶ T) (b : V ⟶ T),
    iSup O = ⊤ ∧ iSup P = ⊤ ∧ (∀ i, IsAffineOpen (O i)) ∧ (∀ j, IsAffineOpen (P j)) ∧
    IsIntegral U ∧ IsIntegral V ∧ IsClosedImmersion a ∧ IsClosedImmersion b ∧
    topologicalKrullDim U ≤ 1 ∧ topologicalKrullDim V ≤ 1 ∧
    Nonempty ((Scheme.Modules.pullback t).obj D ≅ lineDual (columnPower L O F 1)) ∧
    Nonempty ((Scheme.Modules.pullback t).obj E ≅ lineDual (columnPower M P G 1)) ∧
    Nonempty (lineDual (columnPower L O F 1) ≅ ideal a) ∧
    Nonempty (lineDual (columnPower M P G 1) ≅ ideal b) ∧
    CartierPoint a (columnPower L O F 1) X ∧ CartierPoint a (columnPower M P G 1) Y ∧
    CartierPoint b (columnPower M P G 1) Z ∧
    Interpolates (t ≫ q) (columnPower M P G 1) (WP.Geometry.SectionConormal.evaluation Z.i)

variable {D E : W.Modules} {J : CartierPairing A q}
    {I : A →ₗ[ℝ] ℝ} {x y : A} {s r : ℝ} {k d : ℕ}

/-- One local formula per original inverse line and a single ambient
normalization give all three cycle identities, including multiplicities. -/
theorem MixedCartierFlagSlice.scaled [IsProper q]
    (cut : MixedCartierFlagSlice q D E (d - (k + 1)) (k - 1))
    (hx : J.represents D (s • x)) (hy : J.represents E (s • y))
    (hr : J.integral (𝟙 W) = r • I) (hs : s ≠ 0) (hr' : r ≠ 0)
    (hk : 1 ≤ k) (hd : k < d) :
    ScaledInterpolatingCartierSlice K (fun j => I (x ^ (d - j) * y ^ j)) k := by
  obtain ⟨T, t, X, Y, Z, flag, it, L, M, ι, κ, O, P, F, G, U, V, a, b,
    hO, hP, ho, hp, iu, iv, ca, cb, da, db, ⟨d₁⟩, ⟨d₂⟩, ⟨ha⟩, ⟨hb⟩, xx, xy, yy, test⟩ := cut
  let _ := flag.flag.isClosedImmersion
  have ea := cartierEquations_of_framedIdeal a _ O hO ho
    (lineDualFrame _ O (actualFramedLinePower_overFrame L O F 1)) ha
  have eb := cartierEquations_of_framedIdeal b _ P hP hp
    (lineDualFrame _ P (actualFramedLinePower_overFrame M P G 1)) hb
  obtain ⟨hx', hy', hz'⟩ := flag.common_scale hx hy hr hk hd
  refine ⟨T, t ≫ q, inferInstance, X, Y, Z, s ^ d * r, mul_ne_zero (pow_ne_zero _ hs) hr',
    (CartierPairing.double_degree hx hx ea (d₁ ≪≫ ha) d₁ xx).trans hx',
    (CartierPairing.double_degree hx hy ea (d₁ ≪≫ ha) d₂ xy).trans hy',
    (CartierPairing.double_degree hy hy eb (d₂ ≪≫ hb) d₂ yy).trans hz', ?_⟩
  intro _
  exact ⟨it, L, M, ι, κ, O, P, F, G, U, V, a, b, hO, hP, ho, hp,
    iu, iv, ca, cb, da, db, ⟨ha⟩, ⟨hb⟩, xx, xy, yy, test⟩

end WP.NefFoundations
