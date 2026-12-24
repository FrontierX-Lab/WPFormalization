import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-!
# Eventual H⁰ vanishing on a row of genuine twisted line modules

The negative twist of M by the d-th power of L is the internal Hom from
the actual glued power to M. A rational zero of a nonzero section of L
forces vanishing without any bound on the rate of growth.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

/-- Native H⁰ of the Hom sheaf records genuine global module maps. -/
def nativeHomZeroEquiv (L M : X.Modules) :
    actualNativeAffineModuleCohomology q (homSheaf X L M) 0 ≃ (L ⟶ M) := by
  let _ := structureHasExt X
  let V := (affineGroundModuleSheafFunctor q).obj (homSheaf X L M)
  let A := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj V
  exact (Sheaf.H.equiv₀ A isTerminalTop).toEquiv.trans (globalHomEquiv X L M)

private abbrev openUnit (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

/-- The actual sheaf of twists M(-dL) in the original frames. -/
def negativeTwist (L M : X.Modules) {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ openUnit (O i)) (d : ℕ) : X.Modules :=
  homSheaf X (actualZariskiGluedLine O (fun i j => actualOpenFrameTransition O F i j ^ d)) M

variable [IsIntegral X] [IsNoetherian X] [X.IsSeparated]

/-- At fixed M the row of H⁰ terms vanishes eventually. This applies
in particular when M is the fixed j-th power of the other ample line. -/
theorem negativeTwist_eventually_zero (L M : X.Modules)
    {ι κ : Type} (O : ι → X.Opens) (P : κ → X.Opens)
    (F : ∀ i, L.over (O i) ≅ openUnit (O i))
    (G : ∀ j, M.over (P j) ≅ openUnit (P j))
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (hAffO : ∀ i, IsAffineOpen (O i)) (hAffP : ∀ j, IsAffineOpen (P j))
    [Module.Finite K (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤))]
    (t : SheafOfModules.unit X.ringCatSheaf ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ X) (hy : (Scheme.Modules.pullback y).map t = 0) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      Subsingleton (actualNativeAffineModuleCohomology q (negativeTwist L M O F d) 0) := by
  obtain ⟨m, hm⟩ := exists_actualIntegralFramedLinePower_hom_subsingleton
    q L M O P F G hO hP hAffO hAffP t ht y hy
  refine ⟨m, ?_⟩
  intro d hd
  let _ := hm d hd
  let A := actualZariskiGluedLine O (fun i j => actualOpenFrameTransition O F i j ^ d)
  exact (nativeHomZeroEquiv q A M).injective.subsingleton

end WP.NefFoundations.NativeCuts
