import Papers.WP.Proof.AlgebraicGeometry.ActualConductorAffineChartModels
import Papers.WP.Proof.AlgebraicGeometry.ActualConductorAffineSectionCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Present the exact section diagram on an original affine open by
spectra of its literal section rings, and restrict Cartesian scheme
models of the original conductor to those actual affine diagrams. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {W N D X : Scheme.{0}} (a : W ⟶ N) (b : W ⟶ D) (f : N ⟶ X) (g : D ⟶ X)
  (h : a ≫ f = b ≫ g) [IsAffineHom f] [IsAffineHom g] [IsAffineHom (a ≫ f)]
  {U : X.Opens} (hU : IsAffineOpen U)

private abbrev nU := (hU.preimage f).fromSpec
private abbrev dU := (hU.preimage g).fromSpec
private abbrev wU := (hU.preimage (a ≫ f)).fromSpec
private abbrev fR := f.app U
private abbrev gR := g.app U
private abbrev aR := a.app (f ⁻¹ᵁ U)
private abbrev bR := b.appLE (g ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) (by rw [h]; exact le_rfl)

private theorem affineOver_isPullback {Y : Scheme.{0}} (p : Y ⟶ X) [IsAffineHom p] :
    IsPullback (hU.preimage p).fromSpec (Spec.map (p.app U)) p hU.fromSpec := by
  have hp : Spec.map (p.app U) ≫ hU.fromSpec = (hU.preimage p).fromSpec ≫ p := by
    rw [p.app_eq_appLE]
    exact hU.SpecMap_appLE_fromSpec p (hU.preimage p) le_rfl
  refine (IsOpenImmersion.isPullback _ _ _ _ hp.symm ?_).flip
  rw [hU.opensRange_fromSpec, (hU.preimage p).opensRange_fromSpec]

private theorem aSpec_over : Spec.map (aR a f) ≫ nU f hU = wU a f hU ≫ a := by
  rw [aR, a.app_eq_appLE]
  exact (hU.preimage f).SpecMap_appLE_fromSpec a (hU.preimage (a ≫ f)) le_rfl

omit [IsAffineHom f] in
private theorem bSpec_over : Spec.map (bR a b f g h) ≫ dU g hU = wU a f hU ≫ b :=
  (hU.preimage g).SpecMap_appLE_fromSpec b (hU.preimage (a ≫ f)) _

private theorem affineAppLE_eq_of_hom_eq {Y Z : Scheme.{0}} {p q : Y ⟶ Z}
    (h : p = q) (U : Z.Opens) (V : Y.Opens) (hp : V ≤ p ⁻¹ᵁ U) (hq : V ≤ q ⁻¹ᵁ U) :
    p.appLE U V hp = q.appLE U V hq := by
  subst q
  rfl

omit [IsAffineHom f] [IsAffineHom g] [IsAffineHom (a ≫ f)] in
private theorem affineOpen_section_comm :
    f.app U ≫ a.app (f ⁻¹ᵁ U) = g.app U ≫ bR (U := U) a b f g h := by
  rw [← Scheme.Hom.comp_app, bR, ← Scheme.Hom.comp_appLE]
  have hl : (a ≫ f).app U = (a ≫ f).appLE U ((a ≫ f) ⁻¹ᵁ U) le_rfl :=
    (a ≫ f).app_eq_appLE
  exact hl.trans (affineAppLE_eq_of_hom_eq h _ _ _ _)

omit [IsAffineHom f] [IsAffineHom g] [IsAffineHom (a ≫ f)] in
private theorem affineOpen_scheme_comm : Spec.map (aR (U := U) a f) ≫ Spec.map (fR f) =
    Spec.map (bR (U := U) a b f g h) ≫ Spec.map (gR g) := by
  calc
    _ = Spec.map (f.app U ≫ a.app (f ⁻¹ᵁ U)) := (Spec.map_comp _ _).symm
    _ = Spec.map (g.app U ≫ bR (U := U) a b f g h) :=
      congrArg Spec.map (affineOpen_section_comm (U := U) a b f g h)
    _ = _ := Spec.map_comp _ _

/-- The actual spectral conductor chart diagram defined over a genuine
affine open of the original curve. -/
abbrev ActualConductorOpenSpecChart {W₀ N₀ D₀ X₀ : Scheme.{0}}
    (a₀ : W₀ ⟶ N₀) (b₀ : W₀ ⟶ D₀) (f₀ : N₀ ⟶ X₀) (g₀ : D₀ ⟶ X₀)
    (h₀ : a₀ ≫ f₀ = b₀ ≫ g₀) {V : X₀.Opens}
    (T : Type) [CommRing T] [Algebra Γ(X₀, V) T] :=
  ActualConductorAffineChartModel T (Spec.map (aR (U := V) a₀ f₀))
    (Spec.map (bR (U := V) a₀ b₀ f₀ g₀ h₀)) (Spec.map (fR f₀)) (Spec.map (gR g₀))

variable (T : Type) [CommRing T] [Algebra Γ(X, U) T]

private abbrev TT := Spec (CommRingCat.of T)
private abbrev chart := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) T))

private theorem localModelOverAffine {Y Z B : Scheme.{0}} {v : Spec Γ(X, U) ⟶ X}
    {p : Y ⟶ X} {a₀ : B ⟶ Y} {b₀ : B ⟶ Spec Γ(X, U)} {u : Z ⟶ Y} {s : Z ⟶ TT T}
    (H : IsPullback a₀ b₀ p v) (H' : IsPullback u s p (chart (U := U) T ≫ v)) :
    IsPullback (H.lift u (s ≫ chart (U := U) T) (H'.w.trans (Category.assoc _ _ _).symm))
      s b₀ (chart (U := U) T) := by
  let l := H.lift u (s ≫ chart (U := U) T) (H'.w.trans (Category.assoc _ _ _).symm)
  have h₁ : l ≫ a₀ = u := H.lift_fst _ _ _
  have h₂ : l ≫ b₀ = s ≫ chart (U := U) T := H.lift_snd _ _ _
  apply (IsPullback.paste_horiz_iff H h₂).mp
  rw [h₁]
  exact H'

set_option maxHeartbeats 2200000 in
-- Compare the actual local square with the exact Spectra over the original affine open.
/-- A genuine Cartesian model of the original conductor over an actual
affine chart is the same Cartesian model of the original affine
section diagram. -/
def actualConductorOpenSpecChartOfGlobal
    {W' N' D' : Scheme.{0}} (a' : W' ⟶ N') (b' : W' ⟶ D')
    (f' : N' ⟶ TT T) (g' : D' ⟶ TT T)
    (n : N' ⟶ N) (d : D' ⟶ D) (w : W' ⟶ W)
    (HN : IsPullback n f' f (chart (U := U) T ≫ hU.fromSpec))
    (HD : IsPullback d g' g (chart (U := U) T ≫ hU.fromSpec))
    (HW : IsPullback w (a' ≫ f') (a ≫ f) (chart (U := U) T ≫ hU.fromSpec))
    (ha : a' ≫ n = w ≫ a) (hb : b' ≫ d = w ≫ b) (hc : a' ≫ f' = b' ≫ g') :
    ActualConductorOpenSpecChart a b f g h (V := U) T := by
  let FN := affineOver_isPullback hU f
  let FD := affineOver_isPullback hU g
  let FW := affineOver_isPullback hU (a ≫ f)
  let HN' := localModelOverAffine T FN HN
  let HD' := localModelOverAffine T FD HD
  let HW' := localModelOverAffine T FW HW
  let nSpec := FN.lift n (f' ≫ chart (U := U) T) (HN.w.trans (Category.assoc _ _ _).symm)
  let dSpec := FD.lift d (g' ≫ chart (U := U) T) (HD.w.trans (Category.assoc _ _ _).symm)
  let wSpec := FW.lift w ((a' ≫ f') ≫ chart (U := U) T) (HW.w.trans (Category.assoc _ _ _).symm)
  refine ⟨W', N', D', a', b', f', g', nSpec, dSpec, wSpec, HN', HD', ?_, ?_, ?_, hc⟩
  · have hv : Spec.map (aR (U := U) a f) ≫ Spec.map (fR f) = Spec.map ((a ≫ f).app U) := by
      calc
        _ = Spec.map (f.app U ≫ a.app (f ⁻¹ᵁ U)) := (Spec.map_comp _ _).symm
        _ = _ := congrArg Spec.map (Scheme.Hom.comp_app a f U).symm
    rw [hv]
    exact HW'
  · apply (cancel_mono (nU f hU)).mp
    rw [Category.assoc, FN.lift_fst, Category.assoc, aSpec_over a f hU,
      ← Category.assoc, FW.lift_fst]
    exact ha
  · apply (cancel_mono (dU g hU)).mp
    rw [Category.assoc, FD.lift_fst, Category.assoc, bSpec_over a b f g h hU,
      ← Category.assoc, FW.lift_fst]
    exact hb

omit [IsAffineHom f] [IsAffineHom g] [IsAffineHom (a ≫ f)] in
/-- Exact chart section pullbacks around every original point of a
prescribed original affine open give its exact original section square. -/
theorem actualConductorOpenSectionPullback_of_etaleModels
    (H : ∀ x : PrimeSpectrum Γ(X, U),
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra Γ(X, U) T) (_ : Algebra.Etale Γ(X, U) T),
        ∃ (y : PrimeSpectrum T) (M : ActualConductorOpenSpecChart a b f g h (V := U) T),
          y.comap (algebraMap Γ(X, U) T) = x ∧
            IsPullback M.f'.appTop M.g'.appTop M.a'.appTop M.b'.appTop) :
    IsPullback (f.app U) (g.app U) (a.appLE (f ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) le_rfl)
      (bR a b f g h) := by
  let a₀ := Spec.map (aR (U := U) a f)
  let b₀ := Spec.map (bR (U := U) a b f g h)
  let f₀ := Spec.map (fR (U := U) f)
  let g₀ := Spec.map (gR (U := U) g)
  have hh : a₀ ≫ f₀ = b₀ ≫ g₀ := affineOpen_scheme_comm (U := U) a b f g h
  have hS : IsPullback f₀.appTop g₀.appTop a₀.appTop b₀.appTop := by
    apply actualAffineConductorSectionPullback_of_etaleNeighbourhoods a₀ b₀ f₀ g₀ hh
    intro x
    obtain ⟨T, _, _, _, y, M, hy, hM⟩ := H x
    exact ⟨⟨T, actualAffineConductorChartSectionsPullback_of_model T a₀ b₀ f₀ g₀ hh M hM⟩, y, hy⟩
  have hResult : IsPullback (fR (U := U) f) (gR g) (aR a f) (bR a b f g h) := by
    exact hS.of_iso (Scheme.ΓSpecIso _) (Scheme.ΓSpecIso _) (Scheme.ΓSpecIso _) (Scheme.ΓSpecIso _)
      (Scheme.ΓSpecIso_naturality _) (Scheme.ΓSpecIso_naturality _)
      (Scheme.ΓSpecIso_naturality _) (Scheme.ΓSpecIso_naturality _)
  have ha : a.appLE (f ⁻¹ᵁ U) ((a ≫ f) ⁻¹ᵁ U) le_rfl = aR a f := a.appLE_eq_app
  simpa only [ha] using hResult

end WP.AlgebraicGeometry.MarkedCurves
