import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineHomPowerSaturation
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedDegreeOneSectionConversion
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! A genuine zero of a nonzero line section gives eventual
Hom vanishing for its actual powers on the original integral curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev openUnit {X : Scheme.{0}} (U : X.Opens) :=
  SheafOfModules.unit (X.ringCatSheaf.over U)

/-- An actual original frame induces a frame on the literal
module pullback to that open subscheme. -/
def actualOpenFrame_pullbackIso {X : Scheme.{0}} {M : X.Modules} {U : X.Opens}
    (e : M.over U ≅ openUnit U) :
    (Scheme.Modules.pullback U.ι).obj M ≅ unit U.toScheme :=
  (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M ≪≫
    (Scheme.Modules.overFunctorEquiv U).symm.app M ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫
    (Scheme.Modules.overFunctorEquiv U).app (unit X) ≪≫ Scheme.Modules.restrictUnitIso U.ι

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K)) (L M : X.Modules)
  {ι κ : Type} (O : ι → X.Opens) (P : κ → X.Opens)
  (F : ∀ i, L.over (O i) ≅ openUnit (O i))
  (G : ∀ j, M.over (P j) ≅ openUnit (P j))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev U (d : ℕ) := fun i j => u L O F i j ^ d
private abbrev Lpow (d : ℕ) := actualZariskiGluedLine O (U L O F d)
private abbrev res {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction h

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [X.IsSeparated] in
private theorem powerDiag (d : ℕ) (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (U L O F d i i) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal O F, one_pow]

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [X.IsSeparated] in
private theorem powerCocycle (d : ℕ) (i j k : ι) :
    let W := O i ⊓ (O j ⊓ O k)
    res (show W ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (U L O F d i j) *
      res (show W ≤ O j ⊓ O k from inf_le_right) (U L O F d j k) =
        res (show W ≤ O i ⊓ O k from le_inf inf_le_left
          (inf_le_right.trans inf_le_right)) (U L O F d i k) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle O F i j k inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

/-- The real unit frame of a positive power on the original chosen open. -/
abbrev actualFramedLinePower_overFrame (d : ℕ) (i : ι) :=
  actualZariskiGluedLine_overFrame O (U L O F d) (powerDiag L O F d) (powerCocycle L O F d) i

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [X.IsSeparated] in
private theorem frame_coefficient {W : X.Opens} {i : ι} (h : W ≤ O i) {d : ℕ}
    (z : Γ(Lpow L O F d, ⊤)) :
    actualOpenFrameSections
      (actualOpenFrame_restrict h (actualFramedLinePower_overFrame L O F d i)) le_rfl
      (Scheme.Modules.Hom.app ((actualGlobalUnitSectionEquiv (Lpow L O F d)).symm z) W
        (1 : Γ(X, W))) =
      res (le_inf le_top h) (z.val i) := by
  let t := (actualGlobalUnitSectionEquiv (Lpow L O F d)).symm z
  have ht : Scheme.Modules.Hom.app t ⊤ (1 : Γ(X, ⊤)) = z :=
    (actualGlobalUnitSectionEquiv (Lpow L O F d)).apply_symm_apply z
  let k := (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op
  have hMap := PresheafOfModules.naturality_apply t.val k (1 : Γ(X, ⊤))
  change Scheme.Modules.Hom.app t W (X.presheaf.map k 1) =
    (Lpow L O F d).val.map k (Scheme.Modules.Hom.app t ⊤ (1 : Γ(X, ⊤))) at hMap
  rw [map_one, ht] at hMap
  change actualOpenFrameSections
    (actualOpenFrame_restrict h (actualFramedLinePower_overFrame L O F d i)) le_rfl
    (Scheme.Modules.Hom.app t W (1 : Γ(X, W))) = _
  rw [hMap, actualOpenFrameSections_of_restrict]
  change res (le_inf le_rfl h) (res (inf_le_inf_right (O i) le_top) (z.val i)) = _
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 3700000 in
-- Work on one simultaneous actual frame containing the genuine rational zero.
include G in
/-- All sufficiently high original powers have zero Hom into an
actual finite-global-section line if a genuine section of the
original line is nonzero and vanishes at a genuine rational point. -/
theorem exists_actualIntegralFramedLinePower_hom_subsingleton
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (hAffO : ∀ i, IsAffineOpen (O i)) (hAffP : ∀ j, IsAffineOpen (P j))
    [Module.Finite K (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤))]
    (t : unit X ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ X) (hy : (Scheme.Modules.pullback y).map t = 0) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d → Subsingleton (Lpow L O F d ⟶ M) := by
  let x := y (IsLocalRing.closedPoint K)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hP.symm ▸ Opens.mem_top x)
  let W := O i ⊓ P j
  let _ : Nonempty W := ⟨⟨x, hi, hj⟩⟩
  let C (k : ι × κ) := O k.1 ⊓ P k.2
  have hC : iSup C = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top z)
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hP.symm ▸ Opens.mem_top z)
    exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
  let A (d : ℕ) (k : ι × κ) :=
    actualOpenFrame_pullbackIso (actualOpenFrame_restrict (show C k ≤ O k.1 from inf_le_left)
      (actualFramedLinePower_overFrame L O F d k.1))
  let B (k : ι × κ) :=
    actualOpenFrame_pullbackIso (actualOpenFrame_restrict (show C k ≤ P k.2 from inf_le_right)
      (G k.2))
  let z := actualFramedDegreeOneSection L O F hO t
  have hz : z ≠ 0 := actualFramedDegreeOneSection_nonzero L O F hO t ht
  have hZero : x ∉ actualZariskiLinePowerSections_nonvanishing O (u L O F) z :=
    actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero L O F hO y t hy _
  let c := res (show W ≤ (⊤ : X.Opens) ⊓ O i from le_inf le_top inf_le_left) (z.val i)
  have hc₀ : ¬ IsUnit c := by
    intro hUnit
    have hOpen : X.basicOpen c = W := X.basicOpen_of_isUnit hUnit
    have hIc : X.basicOpen c = W ⊓ X.basicOpen (z.val i) :=
      X.basicOpen_res (f := z.val i)
        (homOfLE (show W ≤ (⊤ : X.Opens) ⊓ O i from le_inf le_top inf_le_left)).op
    have : x ∈ X.basicOpen c := hOpen.symm ▸ (show x ∈ W from ⟨hi, hj⟩)
    rw [hIc] at this
    exact hZero (Opens.mem_iSup.mpr ⟨i, this.2⟩)
  have hc : c ≠ 0 := by
    intro h0
    let s := (actualGlobalUnitSectionEquiv (Lpow L O F 1)).symm z
    let a := actualOpenFrame_restrict (show W ≤ O i from inf_le_left)
      (actualFramedLinePower_overFrame L O F 1 i)
    have hCoeff : actualSingleFrameMorphismCoefficient (M := unit X) W
        (Iso.refl (openUnit W)) a s = 0 := (frame_coefficient L O F inf_le_left z).trans h0
    let _ : NoetherianSpace ↥W.toScheme :=
      W.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
    let _ : QuasiCompact W.ι := ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
    have hDense : Dense (W : Set X) := W.isOpen.dense ⟨x, hi, hj⟩
    have hS := actualSingleFrameMorphism_eq_zero_of_coefficient_zero (M := unit X) W hDense
      (Iso.refl (openUnit W)) a C hC
      (fun k => (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso (C k).ι).symm)
      (fun k => (A 1 k).symm) s hCoeff
    apply hz
    exact ((actualGlobalUnitSectionEquiv (Lpow L O F 1)).apply_symm_apply z).symm.trans
      (by rw [show (actualGlobalUnitSectionEquiv (Lpow L O F 1)).symm z = 0 from hS]; rfl)
  let v (d : ℕ) : Γ(Lpow L O F d, ⊤) := ⟨fun i => z.val i ^ d, by
    intro i j
    simpa only [map_pow, pow_one, mul_pow] using congrArg (· ^ d) (z.property i j)⟩
  let a (d : ℕ) := actualOpenFrame_restrict (show W ≤ O i from inf_le_left)
    (actualFramedLinePower_overFrame L O F d i)
  let b := actualOpenFrame_restrict (show W ≤ P j from inf_le_right) (G j)
  let s (d : ℕ) := (actualGlobalUnitSectionEquiv (Lpow L O F d)).symm (v d)
  have hPow (d : ℕ) : actualOpenFrameSections (a d) le_rfl
      (Scheme.Modules.Hom.app (s d) W (1 : Γ(X, W))) = c ^ d := by
    rw [show s d = (actualGlobalUnitSectionEquiv (Lpow L O F d)).symm (v d) from rfl,
      frame_coefficient L O F inf_le_left]
    exact map_pow (res (show W ≤ (⊤ : X.Opens) ⊓ O i from le_inf le_top inf_le_left))
      (z.val i) d
  exact exists_actualFramedLineHomPowerSaturation q W ((hAffO i).inf (hAffP j))
    (Lpow L O F) M b a c hc hc₀ s hPow C hC (fun k => (B k).symm) (fun d k => (A d k).symm)

end WP.AlgebraicGeometry.MarkedCurves
