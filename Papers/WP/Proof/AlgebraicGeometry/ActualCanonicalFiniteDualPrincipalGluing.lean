import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFiniteDualRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineAssociatedModulePrincipalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiModuleOpenSectionComparison

/-! Comparison on genuine principal source opens glues over each
fixed original line chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [IsFinite f]

private abbrev coeffRing (i : Bool) := Γ(projectiveLine K, (linePolynomialChart K i).opensRange)
private abbrev sourceChart (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev sourceRing (i : Bool) := Γ(X, sourceChart f i)
private abbrev hU (i : Bool) : IsAffineOpen (sourceChart f i) :=
  (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f

local instance principalGluingChartSourceAlgebra (i : Bool) :
    Algebra (coeffRing (K := K) i) (sourceRing f i) :=
  (f.app (linePolynomialChart K i).opensRange).hom.toAlgebra

private abbrev fixedDual (i : Bool) := Module.Dual (coeffRing (K := K) i) (sourceRing f i)
local instance principalGluingChartDual (i : Bool) : Module (sourceRing f i) (fixedDual f i) :=
  actualFiniteAlgebraDualModule

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)
  (i : Bool)

private abbrev Q {W : X.Opens} (hW : IsAffineOpen W) :=
  actualAffineMapAlgebra (hW.fromSpec ≫ f ≫ lineStructureMorphism K)

/-- A canonical affine frame and a monic presentation of the same
fixed original line chart on a common affine source subopen. -/
structure ActualCanonicalFiniteDualAffineData (W : X.Opens) where
  frame : X
  leFrame : W ≤ (F frame).originalOpen
  monic : ActualProjectiveLineMonicPresentation f
  chart : monic.chart = i
  point : projectiveLine K
  mem : point ∈ monic.openSet
  leMonic : W ≤ monic.absoluteSourceToOriginal.opensRange

section AffineData

variable {f F i}

/-- Restrict both genuine affine chart inputs along an actual source subopen. -/
def ActualCanonicalFiniteDualAffineData.restrict {W V : X.Opens}
    (d : ActualCanonicalFiniteDualAffineData f F i W) (k : V ≤ W) :
    ActualCanonicalFiniteDualAffineData f F i V :=
  { d with leFrame := k.trans d.leFrame, leMonic := k.trans d.leMonic }

/-- The common affine subopen is inside its literal standard chart preimage. -/
theorem ActualCanonicalFiniteDualAffineData.leChart {W : X.Opens}
    (d : ActualCanonicalFiniteDualAffineData f F i W) : W ≤ sourceChart f i := by
  rw [← d.chart]
  exact actualProjectiveMonicSource_le_fixedChart d.monic d.leMonic

end AffineData

variable [X.IsSeparated] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]

private abbrev canonicalSheaf := actualCanonicalModuleAtlasLine F

private abbrev chartModule := ModuleCat.of (sourceRing f i) (fixedDual f i)

private def actualChartDualAssociated : X.Modules :=
  actualAffineAssociatedModule (hU f i) (chartModule f i)

variable {W V : X.Opens}

private def chartDifferential (hW : IsAffineOpen W)
    (d : ActualCanonicalFiniteDualAffineData f F i W) :
    Γ(canonicalSheaf f F, W) := by
  let := Q f hW
  exact actualCanonicalModuleAtlasLine_sectionsFundamental F hW d.leFrame
    (KaehlerDifferential.D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate d.leChart))

section LocalComparison

variable {f F i}

set_option maxHeartbeats 1050000 in
-- Identify the fixed Boolean standard chart before reading its source action.
private theorem ActualCanonicalFiniteDualAffineData.existsComparison
    (d : ActualCanonicalFiniteDualAffineData f F i W) (hW : IsAffineOpen W) :
    letI := actualProjectiveChartAffineSourceAlgebra d.leChart
    ∃ e : Γ(canonicalSheaf f F, W) ≃ₗ[Γ(X, W)] Γ(X, W) ⊗[sourceRing f i] fixedDual f i,
      e (chartDifferential f F i hW d) =
        -((1 : Γ(X, W)) ⊗ₜ[sourceRing f i] Algebra.trace _ _) := by
  obtain ⟨x, hFrame, C, rfl, y, hy, hC⟩ := d
  exact exists_actualCanonicalAtlasSectionsFixedChartDual F hW hFrame C hC y hy

/-- The normalized finite-dual comparison on the actual affine subopen. -/
def ActualCanonicalFiniteDualAffineData.comparison
    (d : ActualCanonicalFiniteDualAffineData f F i W) (hW : IsAffineOpen W) :
    letI := actualProjectiveChartAffineSourceAlgebra d.leChart
    Γ(canonicalSheaf f F, W) ≃ₗ[Γ(X, W)] Γ(X, W) ⊗[sourceRing f i] fixedDual f i :=
  (d.existsComparison hW).choose

/-- The original differential is sent to the genuine negative trace. -/
theorem ActualCanonicalFiniteDualAffineData.comparison_trace
    (d : ActualCanonicalFiniteDualAffineData f F i W) (hW : IsAffineOpen W) :
    letI := actualProjectiveChartAffineSourceAlgebra d.leChart
    d.comparison hW (chartDifferential f F i hW d) =
      -((1 : Γ(X, W)) ⊗ₜ[sourceRing f i] Algebra.trace _ _) :=
  (d.existsComparison hW).choose_spec

set_option maxHeartbeats 1200000 in
-- Compare two normalized actual section maps on the same original affine ring.
private theorem ActualCanonicalFiniteDualAffineData.comparison_unique
    (d a : ActualCanonicalFiniteDualAffineData f F i W) (hW : IsAffineOpen W) :
    d.comparison hW = a.comparison hW := by
  let := actualProjectiveChartAffineSourceAlgebra d.leChart
  let := Q f hW
  have hda : chartDifferential f F i hW d = chartDifferential f F i hW a := by
    change actualCanonicalModuleAtlasLine_sectionsFundamental F hW d.leFrame
        (KaehlerDifferential.D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate d.leChart)) =
      actualCanonicalModuleAtlasLine_sectionsFundamental F hW a.leFrame
        (KaehlerDifferential.D K Γ(X, W) (actualProjectiveChartAffineSourceCoordinate d.leChart))
    rw [actualCanonicalModuleAtlasLine_sectionsFundamental_compare F hW d.leFrame a.leFrame]
  have hEq : (d.comparison hW) (chartDifferential f F i hW d) =
      (a.comparison hW) (chartDifferential f F i hW d) := by
    rw [d.comparison_trace hW, hda, a.comparison_trace hW]
  let E := (actualCanonicalModuleAtlasLine_sectionFrame F d.leFrame).symm.trans (d.comparison hW)
  have hMaps : (d.comparison hW).toLinearMap = (a.comparison hW).toLinearMap := by
    obtain ⟨x, hFrame, C, rfl, y, hy, hC⟩ := d
    exact actualCanonicalAtlasSectionsFixedChartDifferential_ext F hW hFrame C hC y hy E _ _ hEq
  exact LinearEquiv.toLinearMap_injective hMaps

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
-- Both restricted comparisons use the same actual chart coordinate and trace.
private theorem ActualCanonicalFiniteDualAffineData.comparison_restrict
    (d : ActualCanonicalFiniteDualAffineData f F i W)
    (a : ActualCanonicalFiniteDualAffineData f F i V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) (k : V ≤ W) (s : Γ(canonicalSheaf f F, W)) :
    a.comparison hV (openModuleRestriction (canonicalSheaf f F) k s) =
      actualProjectiveChartFiniteDualTensorRestriction d.leChart k (d.comparison hW s) := by
  obtain ⟨x, hFrame, C, rfl, y, hy, hC⟩ := d
  let dd : ActualCanonicalFiniteDualAffineData f F C.chart W :=
    ⟨x, hFrame, C, rfl, y, hy, hC⟩
  let eW := dd.comparison hW
  let eV := a.comparison hV
  let := Q f hV
  let t := actualProjectiveChartAffineSourceCoordinate (actualProjectiveMonicSource_le_fixedChart C
    (k.trans hC))
  let l := KaehlerDifferential.D K Γ(X, V) t
  have ht : chartDifferential f F C.chart hV a =
      actualCanonicalModuleAtlasLine_sectionsFundamental F hV (k.trans hFrame) l := by
    change actualCanonicalModuleAtlasLine_sectionsFundamental F hV a.leFrame l = _
    rw [actualCanonicalModuleAtlasLine_sectionsFundamental_compare F hV a.leFrame (k.trans hFrame)]
  have hw := dd.comparison_trace hW
  have hv := a.comparison_trace hV
  rw [ht] at hv
  exact actualCanonicalChartFiniteDualRestriction k C hC F hW hV hFrame y hy eW eV hw hv s

end LocalComparison

set_option maxHeartbeats 650000 in
-- Compare the literal associated module and finite dual on the principal source.
private def principalComparison (a : sourceRing f i)
    (d : ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a)) :
    Γ(canonicalSheaf f F, X.basicOpen a) ≃ₗ[Γ(X, X.basicOpen a)]
      Γ(actualChartDualAssociated f i, X.basicOpen a) :=
  (d.comparison ((hU f i).basicOpen a)).trans
    (actualAffineAssociatedModulePrincipalSectionsEquiv (hU f i) (chartModule f i) a)

set_option maxHeartbeats 1550000 in
-- On pure tensors both actual restriction maps are the original ring restriction.
private theorem principalComparison_restrict {a b : sourceRing f i}
    (d : ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a))
    (d' : ActualCanonicalFiniteDualAffineData f F i (X.basicOpen b))
    (k : X.basicOpen b ≤ X.basicOpen a) (s : Γ(canonicalSheaf f F, X.basicOpen a)) :
    principalComparison f F i b d' (openModuleRestriction (canonicalSheaf f F) k s) =
      openModuleRestriction (actualChartDualAssociated f i) k
        (principalComparison f F i a d s) := by
  let := actualProjectiveChartAffineSourceAlgebra (X.basicOpen_le a)
  let := actualProjectiveChartAffineSourceAlgebra (X.basicOpen_le b)
  let T (c : sourceRing f i) :=
    actualAffineAssociatedModulePrincipalSectionsEquiv (hU f i) (chartModule f i) c
  let E := actualProjectiveChartFiniteDualTensorRestriction (X.basicOpen_le a) k
  let u := d.comparison ((hU f i).basicOpen a) s
  change T b (d'.comparison ((hU f i).basicOpen b)
      (openModuleRestriction (canonicalSheaf f F) k s)) =
    openModuleRestriction (actualChartDualAssociated f i) k (T a u)
  rw [d.comparison_restrict d' ((hU f i).basicOpen a) ((hU f i).basicOpen b) k s]
  change T b (E u) = openModuleRestriction (actualChartDualAssociated f i) k (T a u)
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul c m =>
    dsimp only [E, T]
    rw [actualProjectiveChartFiniteDualTensorRestriction_tmul]
    exact (actualAffineAssociatedModulePrincipalSectionsEquiv_restrict_tmul
      (hU f i) (chartModule f i) k c m).symm

private def principalComparisonOn (b : sourceRing f i) (e : V = X.basicOpen b)
    (d : ActualCanonicalFiniteDualAffineData f F i V) :
    Γ(canonicalSheaf f F, V) ≃ₗ[Γ(X, V)] Γ(actualChartDualAssociated f i, V) := by
  subst V
  exact principalComparison f F i b d

private theorem principalComparisonOn_restrict {a b : sourceRing f i}
    (d : ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a))
    (d' : ActualCanonicalFiniteDualAffineData f F i V)
    (e : V = X.basicOpen b) (k : V ≤ X.basicOpen a) (s : Γ(canonicalSheaf f F, X.basicOpen a)) :
    principalComparisonOn f F i b e d' (openModuleRestriction (canonicalSheaf f F) k s) =
      openModuleRestriction (actualChartDualAssociated f i) k
        (principalComparison f F i a d s) := by
  subst V
  exact principalComparison_restrict f F i d d' k s

private abbrev coverIndex :=
  (a : sourceRing f i) × ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a)
private abbrev principalOpen (a : coverIndex f F i) := X.basicOpen a.1

omit [X.IsSeparated] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem principalCover
    (hC : ∀ x ∈ sourceChart f i, ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i,
      f x ∈ C.val.openSet) :
    sourceChart f i ≤ ⨆ a : coverIndex f F i, principalOpen f F i a := by
  intro x hx
  obtain ⟨C, hC⟩ := hC x hx
  let V := (F x).originalOpen ⊓ C.val.absoluteSourceToOriginal.opensRange
  have hxV : x ∈ V := ⟨(F x).originalOpen_mem,
    C.val.absoluteSourceToOriginal_opensRange.symm ▸ hC⟩
  obtain ⟨a, ha, hxa⟩ := (hU f i).exists_basicOpen_le ⟨x, hxV⟩ hx
  let l : ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a) :=
    ⟨x, ha.trans inf_le_left, C.val, C.property, f x, hC, ha.trans inf_le_right⟩
  exact Opens.mem_iSup.mpr ⟨⟨a, l⟩, hxa⟩

private def overlapComparison (a b : coverIndex f F i) :
    Γ(canonicalSheaf f F, principalOpen f F i a ⊓ principalOpen f F i b)
        ≃ₗ[Γ(X, principalOpen f F i a ⊓ principalOpen f F i b)]
      Γ(actualChartDualAssociated f i, principalOpen f F i a ⊓ principalOpen f F i b) :=
  principalComparisonOn f F i (a.1 * b.1) (X.basicOpen_mul a.1 b.1).symm
    (a.2.restrict inf_le_left)

set_option maxHeartbeats 2200000 in
-- Glue the compatible modules on the actual original principal cover.
private def wholeChartSectionComparison
    (hC : ∀ x ∈ sourceChart f i, ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i,
      f x ∈ C.val.openSet) :
    Γ(canonicalSheaf f F, sourceChart f i) ≃ₗ[sourceRing f i]
      Γ(actualChartDualAssociated f i, sourceChart f i) :=
  actualZariskiModuleOpenSectionEquiv (principalOpen f F i) (fun a => X.basicOpen_le a.1)
    (canonicalSheaf f F) (actualChartDualAssociated f i)
    (fun a => principalComparison f F i a.1 a.2)
    (overlapComparison f F i)
    (fun a b x => principalComparisonOn_restrict f F i a.2 (a.2.restrict inf_le_left)
      (X.basicOpen_mul a.1 b.1).symm inf_le_left x)
    (fun a b x => principalComparisonOn_restrict f F i b.2 (a.2.restrict inf_le_left)
      (X.basicOpen_mul a.1 b.1).symm inf_le_right x) (principalCover f F i hC)

/-- Actual canonical sections on an entire fixed original standard
chart give the actual finite-algebra dual of its full original source. -/
def actualCanonicalFiniteDualChartSectionsEquiv
    (hC : ∀ x ∈ sourceChart f i, ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i,
      f x ∈ C.val.openSet) :
    Γ(actualCanonicalModuleAtlasLine F, sourceChart f i) ≃ₗ[sourceRing f i] fixedDual f i :=
  (wholeChartSectionComparison f F i hC).trans
    (actualAffineAssociatedModuleTopSectionsEquiv (hU f i) (chartModule f i)).symm

set_option maxHeartbeats 2200000 in
-- Read the fixed chart comparison on every one of its actual principal refinements.
/-- The comparison on the entire original affine chart restricts to
every normalized affine principal comparison of the original sections. -/
theorem actualCanonicalFiniteDualChartSectionsEquiv_restrict
    (hC : ∀ x ∈ sourceChart f i, ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i,
      f x ∈ C.val.openSet)
    (a : sourceRing f i) (d : ActualCanonicalFiniteDualAffineData f F i (X.basicOpen a))
    (s : Γ(actualCanonicalModuleAtlasLine F, sourceChart f i)) :
    letI := actualProjectiveChartAffineSourceAlgebra (X.basicOpen_le a)
    d.comparison ((hU f i).basicOpen a)
      (openModuleRestriction (canonicalSheaf f F) (X.basicOpen_le a) s) =
      (1 : Γ(X, X.basicOpen a)) ⊗ₜ[sourceRing f i]
        actualCanonicalFiniteDualChartSectionsEquiv f F i hC s := by
  let := actualProjectiveChartAffineSourceAlgebra (X.basicOpen_le a)
  let N' := ModuleCat.of (sourceRing f i) (fixedDual f i)
  let e := actualAffineAssociatedModulePrincipalSectionsEquiv (hU f i) N' a
  let g := actualAffineAssociatedModuleTopSectionsEquiv (hU f i) N'
  let t := wholeChartSectionComparison f F i hC
  apply e.injective
  have hs := actualAffineAssociatedModuleTopSectionsEquiv_restrict (hU f i) N' a
    (actualCanonicalFiniteDualChartSectionsEquiv f F i hC s)
  change openModuleRestriction (actualChartDualAssociated f i) (X.basicOpen_le a)
    (g (g.symm (t s))) = e _ at hs
  rw [LinearEquiv.apply_symm_apply] at hs
  rw [← hs]
  symm
  exact actualZariskiModuleOpenSectionEquiv_restrict (principalOpen f F i)
    (fun z => X.basicOpen_le z.1) _ _ _ _ _ _ (principalCover f F i hC) ⟨a, d⟩ s

end WP.AlgebraicGeometry.MarkedCurves
