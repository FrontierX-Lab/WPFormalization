import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineLaurentDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLinePullbackPolarization

/-! The native H¹ of sufficiently positive pullback powers along an actual
finite map to the projective line vanishes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev u (d : ℕ) := linePositivePowerTransitionFamily K d
private abbrev V (f : X ⟶ projectiveLine K) (i : Bool) := f ⁻¹ᵁ O (K := K) i
private abbrev W (f : X ⟶ projectiveLine K) := f ⁻¹ᵁ (lineOverlap K).opensRange
private abbrev v (f : X ⟶ projectiveLine K) (d : ℕ) :=
  actualZariskiGluedLine_restrictTransition (O (K := K)) (u (K := K) d) f

private abbrev res {Y : Scheme.{0}} {U W : Y.Opens} (h : W ≤ U) :
    Γ(Y, U) →+* Γ(Y, W) := (Y.presheaf.map (homOfLE h).op).hom

private theorem res_comp {Y : Scheme.{0}} {U W T : Y.Opens} (h : W ≤ U) (k : T ≤ W)
    (a : Γ(Y, U)) : res k (res h a) = res (k.trans h) a := by
  change (Y.presheaf.map (homOfLE k).op ((Y.presheaf.map (homOfLE h).op) a)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem res_refl {Y : Scheme.{0}} {U : Y.Opens} (a : Γ(Y, U)) :
    res (le_refl U) a = a := by
  change Y.presheaf.map ((𝟙 U).op) a = a
  simp

private theorem projectiveLineTransition_diag (d : ℕ) (i : Bool) :
    res (show O (K := K) i ≤ O (K := K) i ⊓ O (K := K) i from le_inf le_rfl le_rfl)
      (u (K := K) d i i) = 1 := by
  cases i <;> exact map_one _

private theorem projectiveLineTransition_cocycle (d : ℕ) (i j k : Bool) :
    let T := O (K := K) i ⊓ (O (K := K) j ⊓ O (K := K) k)
    res (show T ≤ O (K := K) i ⊓ O (K := K) j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u (K := K) d i j) *
      res (show T ≤ O (K := K) j ⊓ O (K := K) k from inf_le_right) (u (K := K) d j k) =
      res (show T ≤ O (K := K) i ⊓ O (K := K) k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u (K := K) d i k) := by
  cases i <;> cases j <;> cases k <;>
    simp only [linePositivePowerTransitionFamily, map_one, res_comp, one_mul, mul_one]
  all_goals rw [← map_mul]
  · rw [Units.inv_mul, map_one]
  · rw [Units.mul_inv, map_one]

private theorem res_app (f : X ⟶ projectiveLine K) {U W : (projectiveLine K).Opens}
    (h : W ≤ U) (a : Γ(projectiveLine K, U)) :
    res (f.preimage_mono h) (f.app U a) = f.app W (res h a) :=
  (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a).symm

private theorem source_diag (f : X ⟶ projectiveLine K) (d : ℕ) (i : Bool) :
    res (show V f i ≤ V f i ⊓ V f i from le_inf le_rfl le_rfl) (v f d i i) = 1 := by
  let h : O (K := K) i ≤ O (K := K) i ⊓ O (K := K) i := le_inf le_rfl le_rfl
  change res (f.preimage_mono h) (f.app _ (u (K := K) d i i)) = 1
  rw [res_app f h, projectiveLineTransition_diag, map_one]

private theorem source_cocycle (f : X ⟶ projectiveLine K) (d : ℕ) (i j k : Bool) :
    let T := V f i ⊓ (V f j ⊓ V f k)
    res (show T ≤ V f i ⊓ V f j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (v f d i j) *
      res (show T ≤ V f j ⊓ V f k from inf_le_right) (v f d j k) =
      res (show T ≤ V f i ⊓ V f k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (v f d i k) := by
  let T := O (K := K) i ⊓ (O (K := K) j ⊓ O (K := K) k)
  let hij : T ≤ O (K := K) i ⊓ O (K := K) j :=
    le_inf inf_le_left (inf_le_right.trans inf_le_left)
  let hjk : T ≤ O (K := K) j ⊓ O (K := K) k := inf_le_right
  let hik : T ≤ O (K := K) i ⊓ O (K := K) k :=
    le_inf inf_le_left (inf_le_right.trans inf_le_right)
  change res (f.preimage_mono hij) (f.app _ (u (K := K) d i j)) *
    res (f.preimage_mono hjk) (f.app _ (u (K := K) d j k)) =
      res (f.preimage_mono hik) (f.app _ (u (K := K) d i k))
  rw [res_app f hij, res_app f hjk, res_app f hik, ← map_mul,
    projectiveLineTransition_cocycle]

private theorem cover (f : X ⟶ projectiveLine K) : iSup (V f) = ⊤ := by
  change (⨆ i, f ⁻¹ᵁ O (K := K) i) = ⊤
  have hCover : iSup (O (K := K)) = ⊤ := (lineTwoChartCover K).iSup_opensRange
  rw [← f.preimage_iSup, hCover, f.preimage_top]

/-- The genuine original degree power, with transitions pulled back along the finite map. -/
def actualFiniteProjectiveLinePullbackPower (f : X ⟶ projectiveLine K) (d : ℕ) :
    X.Modules := actualZariskiGluedLine (V f) (v f d)

/-- The chosen atlas presents the pullback of the original scheme-module power. -/
def actualFiniteProjectiveLinePullbackPower_iso (f : X ⟶ projectiveLine K) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (actualProjectiveLinePositivePower K d) ≅
      actualFiniteProjectiveLinePullbackPower f d :=
  actualZariskiGluedLine_pullbackIso (O (K := K)) (u (K := K) d)
    (projectiveLineTransition_diag (K := K) d) (projectiveLineTransition_cocycle (K := K) d)
    f (lineTwoChartCover K).iSup_opensRange

/-- The native cohomology uses the same degree powers as the actual
pulled-back degree-one section ring. -/
def actualFiniteProjectiveLinePullbackPower_transitionIso
    (f : X ⟶ projectiveLine K) (d : ℕ) :
    actualFiniteProjectiveLinePullbackPower f d ≅
      actualZariskiGluedLine (actualFiniteProjectiveLinePullbackOpen f)
        (fun i j => actualFiniteProjectiveLinePullbackTransition f i j ^ d) := by
  have h : v f d = fun i j => actualFiniteProjectiveLinePullbackTransition f i j ^ d := by
    funext i j
    change f.app _ (linePositivePowerTransitionFamily K d i j) =
      (f.app _ (linePositivePowerTransitionFamily K 1 i j)) ^ d
    rw [linePositivePowerTransitionFamily_pow, map_pow]
  exact eqToIso (congrArg (actualZariskiGluedLine (V f)) h)

private abbrev M := @actualFiniteProjectiveLinePullbackPower

private theorem hW (f : X ⟶ projectiveLine K) (b : Bool) : W f ≤ V f b := by
  apply f.preimage_mono
  rw [lineOverlap_range]
  cases b
  · exact inf_le_left
  · exact inf_le_right

private def frame (f : X ⟶ projectiveLine K) (d : ℕ) (i : Bool) :=
  actualZariskiGluedLine_overFrame (V f) (v f d) (source_diag f d) (source_cocycle f d) i

private abbrev chartFrame (f : X ⟶ projectiveLine K) (d : ℕ) (i : Bool) :=
  actualOpenFrameSections (frame f d i) (le_refl _)

private abbrev overlapFrame (f : X ⟶ projectiveLine K) (d : ℕ) (i : Bool) :=
  actualOpenFrameSections (frame f d i) (hW f i)

private abbrev lineRes (f : X ⟶ projectiveLine K) (d : ℕ) (i : Bool)
    (a : Γ(M f d, V f i)) : Γ(M f d, W f) :=
  ((M f d).val.map (homOfLE (hW f i)).op).hom a

private theorem overlapFrame_change (f : X ⟶ projectiveLine K) (d : ℕ) (s : Γ(M f d, W f)) :
    overlapFrame f d true s = f.app ((lineOverlap K).opensRange)
      (linePositivePowerTransition K d) * overlapFrame f d false s := by
  have h := actualZariskiGluedLine_overFrame_transition (V f) (v f d)
    (source_diag f d) (source_cocycle f d) (hW f true) (hW f false) s
  let L := (lineOverlap K).opensRange
  let ht : L ≤ O (K := K) true ⊓ O (K := K) false := by
    rw [inf_comm, ← lineOverlap_range K]
  let hu : O (K := K) true ⊓ O (K := K) false ≤ L := by
    rw [inf_comm, ← lineOverlap_range K]
  change overlapFrame f d true s =
    res (f.preimage_mono ht) (f.app _ (u (K := K) d true false)) *
      overlapFrame f d false s at h
  have hUnit := linePositivePowerTransitionFamily_true_false K d
  change u (K := K) d true false = res hu (linePositivePowerTransition K d) at hUnit
  rw [res_app f ht, hUnit, res_comp, res_refl] at h
  exact h

private theorem frame_restriction (f : X ⟶ projectiveLine K) (d : ℕ) (i : Bool)
    (value : Γ(X, V f i)) :
    overlapFrame f d i (lineRes f d i ((chartFrame f d i).symm value)) =
      res (hW f i) value := by
  have h := actualOpenFrameSections_restrict (frame f d i)
    (le_refl _) (hW f i) ((chartFrame f d i).symm value)
  change overlapFrame f d i (lineRes f d i ((chartFrame f d i).symm value)) =
    res (hW f i) (chartFrame f d i ((chartFrame f d i).symm value)) at h
  rwa [LinearEquiv.apply_symm_apply] at h

private abbrev S (f : X ⟶ projectiveLine K) (d : ℕ) : AdditiveSheaves X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (M f d)

private theorem split (f : X ⟶ projectiveLine K) [IsFinite f] :
    ∃ bound : ℕ, ∀ d ≥ bound, ∀ z : (S f d).obj.obj (op (V f false ⊓ V f true)),
      ∃ a : (S f d).obj.obj (op (V f false)), ∃ b : (S f d).obj.obj (op (V f true)),
        abRes (S f d) inf_le_right b - abRes (S f d) inf_le_left a = z := by
  obtain ⟨bound, hBound⟩ := exists_actualFiniteProjectiveLine_sectionDifference f
  refine ⟨bound, fun d hd => ?_⟩
  have hW_eq : V f false ⊓ V f true = W f := by
    change f ⁻¹ᵁ (O (K := K) false ⊓ O (K := K) true) = W f
    rw [← lineOverlap_range K]
  suffices hs : ∀ (U : X.Opens) (h : U = W f) (hi : U ≤ V f false) (hj : U ≤ V f true)
      (z : (S f d).obj.obj (op U)),
      ∃ a : (S f d).obj.obj (op (V f false)), ∃ b : (S f d).obj.obj (op (V f true)),
        abRes (S f d) hj b - abRes (S f d) hi a = z from
    hs _ hW_eq inf_le_left inf_le_right
  intro U h hi hj z
  subst U
  obtain ⟨s₀, s₁, h⟩ := hBound d hd (overlapFrame f d true z)
  refine ⟨(chartFrame f d false).symm s₀, (chartFrame f d true).symm s₁,
    (overlapFrame f d true).injective ?_⟩
  change overlapFrame f d true
    (lineRes f d true ((chartFrame f d true).symm s₁) -
      lineRes f d false ((chartFrame f d false).symm s₀)) = _
  rw [map_sub, frame_restriction, overlapFrame_change, frame_restriction]
  exact h

private theorem sourceChartAffine (f : X ⟶ projectiveLine K) [IsFinite f] (i : Bool) :
    IsAffineOpen (V f i) :=
  (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f

private def sourceChartIso (f : X ⟶ projectiveLine K) [IsFinite f] (d : ℕ) (i : Bool) :
    (openRestriction (sourceChartAffine f i).fromSpec).obj (S f d) ≅
      structureAb (Spec Γ(X, V f i)) := by
  let A := sourceChartAffine f i
  let e := A.isoSpec
  let a := actualZariskiGluedLine_restrictFrame (V f) (v f d)
    (source_diag f d) (source_cocycle f d) i
  let h : e.inv ≫ (V f i).ι = A.fromSpec := rfl
  let j := (Scheme.Modules.restrictFunctorCongr h.symm).app (M f d)
  let k := (Scheme.Modules.restrictFunctorComp e.inv (V f i).ι).app (M f d)
  exact (SheafOfModules.toSheaf _).mapIso
    (j ≪≫ k ≪≫ (Scheme.Modules.restrictFunctor e.inv).mapIso a ≪≫
      Scheme.Modules.restrictUnitIso e.inv)

set_option maxHeartbeats 1700000 in
-- The actual additive cohomology follows from the twisted difference and the affine unit frames.
/-- Every sufficiently high pullback power has vanishing native first
cohomology on the entire original finite source, including reducible curves. -/
theorem exists_actualFiniteProjectiveLinePullbackPower_nativeH1_subsingleton
    (f : X ⟶ projectiveLine K) [IsFinite f] :
    letI := structureHasExt X
    ∃ bound : ℕ, ∀ d ≥ bound,
      Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj
        (actualFiniteProjectiveLinePullbackPower f d)).H 1) := by
  let := structureHasExt X
  obtain ⟨bound, hSplit⟩ := split f
  refine ⟨bound, fun d hd => ?_⟩
  let e : S f d ⟶ Injective.under (S f d) := Injective.ι (S f d)
  let p := cokernel.π e
  let T := ShortComplex.mk e p (cokernel.condition e)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel e }
  apply subsingleton_H1_of_global_surjective T hT
  refine global_surjective_of_two_open_charts (V f) (cover f) (hSplit d hd)
    e p (cokernel.condition e) hT ?_
  intro b
  have hLift := affineChart_surjective_of_kernel_restrictionIso
    (sourceChartAffine f b).fromSpec (sourceChartIso f d b) e p (cokernel.condition e) hT
  rw [Scheme.Hom.image_top_eq_opensRange, (sourceChartAffine f b).opensRange_fromSpec] at hLift
  exact hLift

/-- The pullback of the original positive-power sheaf has zero native H¹
for every sufficiently large degree. -/
theorem exists_actualFiniteProjectiveLine_schemePullback_nativeH1_subsingleton
    (f : X ⟶ projectiveLine K) [IsFinite f] :
    letI := structureHasExt X
    ∃ bound : ℕ, ∀ d ≥ bound,
      Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj
        ((Scheme.Modules.pullback f).obj (actualProjectiveLinePositivePower K d))).H 1) := by
  let := structureHasExt X
  obtain ⟨bound, hb⟩ := exists_actualFiniteProjectiveLinePullbackPower_nativeH1_subsingleton f
  refine ⟨bound, fun d hd => ?_⟩
  let e := ((SheafOfModules.toSheaf X.ringCatSheaf) ⋙
    Sheaf.functorH (Opens.grothendieckTopology X) 1).mapIso
      (actualFiniteProjectiveLinePullbackPower_iso f d)
  refine ⟨fun a b => (ConcreteCategory.bijective_of_isIso e.hom).injective ?_⟩
  exact (hb d hd).elim _ _

end WP.AlgebraicGeometry.ProjectiveH1
