import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityNormalizedSections
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueDivisorH1
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedClosedCoverDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorCover
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Construct a genuine complementary section of the actual third-mark
Cartier line on the original field trinion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.RelativeP1 WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
private abbrev A := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
private abbrev ρ := Polynomial.evalRingHom (0 : K)
private abbrev L := Line K K (ρ K)
private abbrev p₀ := toBase K K (ρ K)
private abbrev s₀ : Fin 3 → (Spec (CommRingCat.of K) ⟶ L K) :=
  ![chartMark K K (ρ K) false 0, chartMark K K (ρ K) false 1, chartMark K K (ρ K) true 0]

private theorem ratioHom_transport {C : Type*} [Category C] {E H H' : C}
    {a₀ a₁ : E ⟶ H} {b₀ b₁ : E ⟶ H'} {e : H ⟶ H'}
    (h₀ : a₀ ≫ e = b₀) (h₁ : a₁ ≫ e = b₁) [IsIso a₀] [IsIso b₀] :
    b₁ ≫ inv b₀ = a₁ ≫ inv a₀ := by
  apply (cancel_mono b₀).mp
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← h₀, Category.assoc,
    IsIso.inv_hom_id_assoc, h₁]

set_option maxHeartbeats 2800000 in
-- The canonical pullback-composition map and the transported line identify both quotients.
private theorem markRatio_transport {K : Type} [CommRing K] {X Y : Scheme.{0}}
    (f : Y ⟶ X) (τ : Spec (CommRingCat.of K) ⟶ Y) (σ : Spec (CommRingCat.of K) ⟶ X)
    (h : τ ≫ f = σ) {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (t₀ t₁ : unit X ⟶ M) (u₀ u₁ : unit Y ⟶ N)
    (h₀ : pull f t₀ ≫ e.hom = u₀) (h₁ : pull f t₁ ≫ e.hom = u₁)
    [IsIso (pull σ t₀)] :
    ∃ _ : IsIso (pull τ u₀), actualMarkedLineRatio u₀ τ u₁ = actualMarkedLineRatio t₀ σ t₁ := by
  subst σ
  let P := Scheme.Modules.pullback τ
  let E := unitPullbackIso τ
  have hh (t : unit X ⟶ M) (u : unit Y ⟶ N) (w : pull f t ≫ e.hom = u) :
      pull τ (pull f t) ≫ P.map e.hom = pull τ u := by
    change (E.inv ≫ P.map (pull f t)) ≫ P.map e.hom = E.inv ≫ P.map u
    rw [Category.assoc, ← P.map_comp, w]
  let : IsIso (pull τ (pull f t₀)) :=
    (actualMarkedLinePullSection_isIso_comp_iff f τ t₀).mpr inferInstance
  have hGen : IsIso (pull τ u₀) := by
    rw [← hh t₀ u₀ h₀]
    infer_instance
  let : IsIso (pull τ u₀) := hGen
  let Z := Spec (CommRingCat.of K)
  have hA := ratioHom_transport (C := Z.Modules) (hh t₀ u₀ h₀) (hh t₁ u₁ h₁)
  let D := (Scheme.Modules.pullbackComp τ f).hom.app M
  have hd (t : unit X ⟶ M) : pull τ (pull f t) ≫ D = pull (τ ≫ f) t :=
    actualUnitSourceSection_pullbackComp τ f t
  have hB := ratioHom_transport (C := Z.Modules) (hd t₀) (hd t₁)
  refine ⟨hGen, ?_⟩
  exact congrArg (fun m : unit Z ⟶ unit Z =>
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom (unitCoefficient m)) (hA.trans hB.symm)

set_option maxHeartbeats 1600000 in
-- The actual normalized field isomorphism transports the original mark and line.
/-- The true Cartier line on the actual field trinion has a complementary
section with the normalized ratios at its two finite marks and generating
at the original third mark. -/
theorem exists_actualTrinionFibre_normalizedComplementarySection :
    let B := A F K y
    let d := actualSingleMarkDivisorSection B 2
    ∃ (t : unit B.prestable.curve ⟶ actualSingleMarkDivisorLine B 2)
      (_ : IsIso (pull (B.prestable.marks 0) d))
      (_ : IsIso (pull (B.prestable.marks 1) d)),
      IsIso (pull (B.prestable.marks 2) t) ∧
        actualMarkedLineRatio d (B.prestable.marks 0) t = 0 ∧
        actualMarkedLineRatio d (B.prestable.marks 1) t = 1 := by
  let B := A F K y
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K y).default
  have hbase : basePoint K K (ρ K) = 𝟙 _ := by
    rw [basePoint, ← Spec.map_id]
    congr 1
    ext r
    exact Polynomial.eval_C
  let : IsIso (basePoint K K (ρ K)) := hbase ▸ inferInstanceAs (IsIso (𝟙 _))
  let : IsIso (toLine K K (ρ K)) := by
    change IsIso (pullback.fst (lineStructureMorphism K) (basePoint K K (ρ K)))
    infer_instance
  let n := asIso (toLine K K (ρ K))
  let f := a.iso ≪≫ n.symm
  have hp : n.hom ≫ lineStructureMorphism K = p₀ K := by
    change pullback.fst _ _ ≫ _ = pullback.snd _ _
    rw [pullback.condition]
    exact (congrArg (fun g => pullback.snd (lineStructureMorphism K) (basePoint K K (ρ K)) ≫ g)
      hbase).trans (Category.comp_id _)
  have hGround : f.hom ≫ p₀ K = B.prestable.projection := by
    rw [← hp]
    change (a.iso.hom ≫ n.inv) ≫ n.hom ≫ lineStructureMorphism K = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact a.hom_over
  have hStd (i : Fin 3) : s₀ K i ≫ n.hom = specialPoint K i := by
    calc
      _ = originalRelativeMark K (basePoint K K (ρ K)) i ≫ n.hom :=
        congrArg (· ≫ n.hom) (originalRelativeMark_charts K K (ρ K) i).symm
      _ = basePoint K K (ρ K) ≫ specialPoint K i := originalRelativeMark_fst K _ i
      _ = _ := (congrArg (· ≫ specialPoint K i) hbase).trans (Category.id_comp _)
  have hMark (i : Fin 3) : B.prestable.marks i ≫ f.hom = s₀ K i := by
    apply (cancel_mono n.hom).mp
    have hf : f.hom ≫ n.hom = a.iso.hom := by
      change (a.iso.hom ≫ n.inv) ≫ n.hom = _
      exact (Category.assoc _ _ _).trans
        ((congrArg (a.iso.hom ≫ ·) n.inv_hom_id).trans (Category.comp_id _))
    calc
      _ = B.prestable.marks i ≫ (f.hom ≫ n.hom) := Category.assoc _ _ _
      _ = B.prestable.marks i ≫ a.iso.hom := congrArg (B.prestable.marks i ≫ ·) hf
      _ = specialPoint K i := a.marks i
      _ = _ := (hStd i).symm
  let C := stableMarkedCurveFamilyOfMarkedIso B (p₀ K) (s₀ K) ⟨f,hGround,hMark⟩
  let e := actualSingleMarkDivisorLine_pullbackIso_of_markedIso B C f 2 (hMark 2)
  let j (b : Bool) := polynomialChart K K (ρ K) b
  let c := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  let hc (b : Bool) :
      IsIso (comparison (j b) (ideal (C.prestable.marks 2)) (unit C.prestable.curve)) :=
    actualSingleMarkDivisorLine_homComparison_isIso_over_any_base C 2 (j b)
  obtain ⟨g,hg,hDen,hRat⟩ := exists_actualRelativeInfinity_normalizedSection K hc
  let g' : ideal (C.prestable.marks 2) ⟶ unit C.prestable.curve := g
  let t : unit (L K) ⟶ actualSingleMarkDivisorLine C 2 := actualFunctionalUnitSection g'
  let u := pull f.hom t ≫ e.hom
  let d := actualSingleMarkDivisorSection C 2
  let d' := actualSingleMarkDivisorSection B 2
  let : IsIso (pull (j true) t) := hg
  have hPull : IsIso (pull c (pull (j true) t)) := by
    change IsIso ((unitPullbackIso c).inv ≫ (Scheme.Modules.pullback c).map (pull (j true) t))
    infer_instance
  have hGen : IsIso (pull (s₀ K 2) t) :=
    (actualMarkedLinePullSection_isIso_comp_iff (j true) c t).mp hPull
  have hA : IsIso (pull (B.prestable.marks 2 ≫ f.hom) t) := by rw [hMark]; exact hGen
  let : IsIso (pull (B.prestable.marks 2) (pull f.hom t)) :=
    (actualMarkedLinePullSection_isIso_comp_iff f.hom (B.prestable.marks 2) t).mpr hA
  have hGen' : IsIso (pull (B.prestable.marks 2) u) := by
    change IsIso ((unitPullbackIso (B.prestable.marks 2)).inv ≫
      (Scheme.Modules.pullback (B.prestable.marks 2)).map (pull f.hom t ≫ e.hom))
    rw [Functor.map_comp, ← Category.assoc]
    change IsIso (pull (B.prestable.marks 2) (pull f.hom t) ≫
      (Scheme.Modules.pullback (B.prestable.marks 2)).map e.hom)
    infer_instance
  have hgAffine : f.hom ≫ p₀ K = B.prestable.projection ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    have h : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    rw [h,Spec.map_id,Category.comp_id]
    exact hGround
  let eI := actualSectionIdeal_pullbackIso_of_iso
    (B.prestable.marks 2) (C.prestable.marks 2) f (hMark 2)
  have hInc : eI.hom ≫ inclusion (B.prestable.marks 2) =
      pullUnitFunctional f.hom (inclusion (C.prestable.marks 2)) :=
    actualSectionIdeal_pullbackIso_of_iso_inclusion _ _ f (hMark 2)
  have hInc' : eI.inv ≫ pullUnitFunctional f.hom (inclusion (C.prestable.marks 2)) =
      inclusion (B.prestable.marks 2) := by
    rw [← hInc, Iso.inv_hom_id_assoc]
  have hd : pull f.hom d ≫ e.hom = d' := by
    change pull f.hom (actualFunctionalUnitSection (inclusion (C.prestable.marks 2))) ≫
      comparison f.hom (ideal (C.prestable.marks 2)) (unit C.prestable.curve) ≫
        (homIso B.prestable.curve eI (unitPullbackIso f.hom)).hom = _
    calc
      _ = actualFunctionalUnitSection
          (eI.inv ≫ pullUnitFunctional f.hom (inclusion (C.prestable.marks 2))) :=
        actualFunctionalUnitSection_pullback_transport (p₀ K) B.prestable.projection
          f.hom hgAffine (inclusion (C.prestable.marks 2)) eI
      _ = d' := congrArg actualFunctionalUnitSection hInc'
  let : IsIso (pull (s₀ K 0) d) := hDen 0
  let : IsIso (pull (s₀ K 1) d) := hDen 1
  obtain ⟨hDen₀,hRat₀⟩ :=
    markRatio_transport f.hom (B.prestable.marks 0) (s₀ K 0) (hMark 0) e d t d' u hd rfl
  obtain ⟨hDen₁,hRat₁⟩ :=
    markRatio_transport f.hom (B.prestable.marks 1) (s₀ K 1) (hMark 1) e d t d' u hd rfl
  exact ⟨u,hDen₀,hDen₁,hGen',hRat₀.trans (hRat 0),hRat₁.trans (hRat 1)⟩

end WP.AlgebraicGeometry.MarkedCurves
