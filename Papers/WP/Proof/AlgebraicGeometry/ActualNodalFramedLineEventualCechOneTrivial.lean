import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLineEventualOrderedCech
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialLineHomDetectionAtAttachment

/-! Eventual positive Čech exactness for the original powers when one
normalized component is trivial and attached to a positive component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.GroundSections WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsNoetherian X] [X.IsSeparated] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {g : ℕ} (P : PrestableFieldFibre q g)
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (k : Fin (n + 1))
    (B : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (L : X.Modules) {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev M := actualCanonicalModuleAtlasLine B
private abbrev H (i : X) := (B i).originalOpen
private abbrev G (i : X) := actualOpenFrame_ofScheme (actualCanonicalModuleAtlasLine_frame B i)
private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O F i j ^ d)
private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3800000 in
-- Apply the existing integral saturation theorem on this one actual component.
omit [IsAlgClosed K] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsReduced X] in
/-- A genuine zero on one original normalized component gives the
eventual high-power Hom bound needed on that component. -/
theorem exists_actualNodalFramedLinePower_componentHom_subsingleton
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (j : Fin (n + 1))
    (hZero : ∃ (y : Spec (CommRingCat.of K) ⟶ N e j)
      (t : unit (N e j) ⟶ (Scheme.Modules.pullback (ν e j)).obj L),
      t ≠ 0 ∧ (Scheme.Modules.pullback y).map t = 0)
    (hFinite : Module.Finite K (((affineGroundModuleSheafFunctor (ν e j ≫ q)).obj
      ((Scheme.Modules.pullback (ν e j)).obj (M q B))).obj.obj (op ⊤))) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      Subsingleton ((Scheme.Modules.pullback (ν e j)).obj (power L O F d) ⟶
        (Scheme.Modules.pullback (ν e j)).obj (M q B)) := by
  let A := actualReducedCurveComponent (e j)
  let i := actualReducedCurveComponentι (e j)
  let f := ν e j
  let _ : IsFinite (actualIntegralSchemeNormalizationMap A) :=
    actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let _ : IsFinite f := inferInstanceAs (IsFinite (actualIntegralSchemeNormalizationMap A ≫ i))
  let r := f ≫ q
  let _ : IsProper r := inferInstance
  let _ : IsLocallyNoetherian (N e j) := LocallyOfFiniteType.isLocallyNoetherian r
  let _ : CompactSpace (N e j) := QuasiCompact.compactSpace_of_compactSpace r
  let _ : IsNoetherian (N e j) := ⟨⟩
  let _ : (N e j).IsSeparated := ⟨by rw [← terminal.comp_from r]; infer_instance⟩
  have hH : iSup (H q B) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (B x).originalOpen_mem⟩
  let LN := (Scheme.Modules.pullback f).obj L
  let MN := (Scheme.Modules.pullback f).obj (M q B)
  let ON (i : ι) := f ⁻¹ᵁ O i
  let HN (i : X) := f ⁻¹ᵁ H q B i
  let FN := actualRankOneFrame_pullback O F f (Iso.refl LN) hO
  let GN := actualRankOneFrame_pullback (H q B) (G q B) f (Iso.refl MN) hH
  let _ : Module.Finite K (((affineGroundModuleSheafFunctor r).obj MN).obj.obj (op ⊤)) := hFinite
  obtain ⟨y, s, hs, hy⟩ := hZero
  obtain ⟨m, hm⟩ := exists_actualIntegralFramedLinePower_hom_subsingleton
    r LN MN ON HN FN GN (f.iSup_preimage_eq_top hO) (f.iSup_preimage_eq_top hH)
    (fun i => (hAff i).preimage f) (fun i => (B i).originalOpen_isAffine.preimage f) s hs y hy
  refine ⟨m, fun d hd => ?_⟩
  let E := actualZariskiLinePower_pullbackIso O F f hO d
  have hU : (fun i l => (actualOpenFrameTransition ON FN i l : Γ(N e j, ON i ⊓ ON l))) =
      actualZariskiGluedLine_restrictTransition O (u L O F) f :=
    actualRankOneFrame_pullback_transition O F f (Iso.refl LN) hO
  let E' := E ≪≫ eqToIso (congrArg (fun v => actualZariskiGluedLine ON
    (fun i j => v i j ^ d)) hU.symm)
  have hSub := hm d hd
  exact ⟨fun a b => (cancel_epi E'.inv).mp (hSub.elim (E'.inv ≫ a) (E'.inv ≫ b))⟩

set_option maxRecDepth 3900 in
set_option maxHeartbeats 4700000 in
-- Canonical duality applies after detecting a global Hom at the actual attachment.
include P in
/-- Eventual Hom vanishing on the other normalized components yields
eventual positive Čech exactness, with the constant on the trivial
component forced to vanish at an original attachment. -/
theorem exists_actualNodalFramedLinePower_orderedCech_positiveExact_of_oneTrivialComponent
    (hO : iSup O = ⊤)
    (hLocal : ∀ (j : {j : Fin (n + 1) // j ≠ k}), ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      Subsingleton ((Scheme.Modules.pullback (ν e j.val)).obj (power L O F d) ⟶
        (Scheme.Modules.pullback (ν e j.val)).obj (M q B)))
    (hPower : ∀ d, Nonempty ((Scheme.Modules.pullback (ν e k)).obj (power L O F d) ≅ unit (N e k)))
    (hCanonical : (Scheme.Modules.pullback (ν e k)).obj (M q B) ≅ unit (N e k))
    (hConst : Function.Surjective (constants (ν e k ≫ q)))
    (hAttach : ∃ (j : Fin (n + 1)) (_ : j ≠ k) (x : Spec (CommRingCat.of K) ⟶ N e k)
      (y : Spec (CommRingCat.of K) ⟶ N e j), x ≫ ν e k ≫ q = 𝟙 _ ∧ x ≫ ν e k = y ≫ ν e j) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      ∀ {v : ℕ} (V : Fin v → X.Opens), iSup V = ⊤ → (∀ i, IsAffineOpen (V i)) →
        actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
          ((affineGroundModuleSheafFunctor q).obj (power L O F d)) V) := by
  classical
  choose bound hBound using hLocal
  let m := Finset.univ.sup bound
  refine ⟨m, fun d hd v V hV hAffV => ?_⟩
  let D := power L O F d
  let _ : D.IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let _ : D.IsQuasicoherent := inferInstance
  let E := actualFramedLinePower_overFrame L O F d
  let W (i : ι × X) := O i.1 ⊓ H q B i.2
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨(i, x), hi, (B x).originalOpen_mem⟩
  let A₁ (i : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show W i ≤ O i.1 from inf_le_left) (E i.1))).symm
  let A₂ (i : ι × X) := (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
    (show W i ≤ H q B i.2 from inf_le_right) (G q B i.2))).symm
  have hGood (j : Fin (n + 1)) (hj : j ≠ k) :
      Subsingleton ((Scheme.Modules.pullback (ν e j)).obj D ⟶
        (Scheme.Modules.pullback (ν e j)).obj (M q B)) := by
    let z : {j : Fin (n + 1) // j ≠ k} := ⟨j, hj⟩
    have hm : bound z ≤ m := Finset.le_sup (f := bound) (Finset.mem_univ z)
    exact hBound z d (hm.trans hd)
  obtain ⟨a⟩ := hPower d
  have hHom : Subsingleton (D ⟶ M q B) :=
    actualNormalizedLineHom_subsingleton_of_oneTrivialComponent q e k D (M q B) W hW
      A₁ A₂ hGood a hCanonical hConst hAttach
  have hH1 : Subsingleton (actualNativeAffineModuleCohomology q D 1) := by
    apply actualPrestableCanonicalHomSubsingleton_nativeH1 q P B D O E hO
    exact ⟨fun a b => (globalHomEquiv X D (M q B)).injective (hHom.elim _ _)⟩
  exact actualNodal_orderedCech_positiveExact_of_nativeH1_zero q P.nodal P.dimension.le e D V hV
    hAffV hH1

end WP.AlgebraicGeometry.MarkedCurves
