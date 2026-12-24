import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverPairSides
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverNestedMean
import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverPairPartition

/-! The actual simultaneous descriptor of two native cubic caps is either
a planar star or the original outer--inner nested path. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.Geometry.HyperbolicThin WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.Critical WP.V5.Stage1.NestedPlanar WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.NestedPlanarRecognition

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _=>0))
local notation "B" => A.model g n X
local notation "C" => NativeCrossoverCandidates A hc T β X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local notation "L" => crossoverCapLength g
local notation "S" s:max => nativeCrossoverPlanarLabels A hc T β X s

/-- Incomparable actual cusp sides give the disjoint-star catalogue
entry for the exact same ordered physical pair. -/
theorem native_crossover_disjoint_candidate (hg : 1 ≤ g) (hL : L < 2*epsilon)
    (s : Fin 2 → C) (hinj : Function.Injective s)
    (hfree : ¬ (S (s 0) ⊂ S (s 1) ∨ S (s 1) ⊂ S (s 0))) :
    ∃ d : NativeCrossoverDisjointCandidates A hc T β X,
      d.2.2.val = nativeCrossoverPairWindow A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL s hinj := by
  let σ := nativeCrossoverPairWindow A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL s hinj
  obtain ⟨o,hI,_⟩ := exists_unique_catalogue A T hc X (β X) σ
  have hF (i : Fin 2) : (T.cut o).PlanarSide i (S (s i)) :=
    (hI.some.planarSide i _).mp (native_crossover_pair_planar_sides A hc T β X hg hL s hinj i)
  obtain ⟨f,hf⟩ := crossover_catalogue_star_of_incomparable_sides T hg o (fun i => S (s i)) hF hfree
  let j (i : Fin 2) := (s i).1
  have he : (fun i : Fin 2 => (S (s i)).card) = fun i => (j i).val+2 :=
    funext (fun i => native_crossover_planar_labels_card A hc T β X (s i))
  let p : GeneralPlanarStarOrbit T g n 2 (fun i => (j i).val+2) :=
    ⟨o, by rw [←he]; exact ⟨f, hf⟩⟩
  exact ⟨⟨j,p,σ,hI⟩,rfl⟩

/-- Strictly nested actual cusp sides give the path entry in its outer
then inner orientation, with the original pair preserved. -/
theorem native_crossover_nested_candidate (hg : 17 ≤ g) (hL : L < 2*epsilon)
    (s : Fin 2 → C) (hinj : Function.Injective s)
    (hstrict : S (s 1) ⊂ S (s 0)) :
    ∃ d : NativeCrossoverNestedCandidates A hc T β X,
      d.2.2.2.val = nativeCrossoverPairWindow A hc T X (chosenSourceLift (A.model g n X).surface) (β X) (by omega) hL s hinj := by
  let σ := nativeCrossoverPairWindow A hc T X (chosenSourceLift (A.model g n X).surface) (β X) (by omega) hL s hinj
  obtain ⟨o,hI,_⟩ := exists_unique_catalogue A T hc X (β X) σ
  have hF (i : Fin 2) : (T.cut o).PlanarSide i (S (s i)) :=
    (hI.some.planarSide i _).mp (native_crossover_pair_planar_sides A hc T β X (by omega) hL s hinj i)
  have hCard (i : Fin 2) : (S (s i)).card = (s i).1.val+2 :=
    native_crossover_planar_labels_card A hc T β X (s i)
  have hInner : (S (s 1)).Nonempty := Finset.card_pos.mp (by rw [hCard]; omega)
  obtain ⟨F,hF₀,hInnerCount,hOuterCount⟩ := nested_planar_cut_realization
    (T.cut o) (by omega) (T.cut_connected o) (T.cut_euler o)
      (S (s 0)) (S (s 1)) (hF 0) (hF 1) hstrict hInner
  let a := cutCuspHistogram F.cusps 1
  let b := cutCuspHistogram F.cusps 2
  change b = (S (s 1)).card at hInnerCount
  change a+b = (S (s 0)).card at hOuterCount
  obtain ⟨ha,hb,hab⟩ := realized_path_cusp_ranges T o F hF₀
  change 1 ≤ a at ha
  change 2 ≤ b at hb
  change a+b ≤ n at hab
  let j := (s 1).1
  let i : Fin n := ⟨a-1,by omega⟩
  have hi : i.val+1 = a := by dsimp [i]; omega
  have hj : j.val+2 = b := (hCard 1).symm.trans hInnerCount.symm
  have hIndex : i.val+j.val+1 = (s 0).1.val := by
    rw [hCard 0] at hOuterCount
    omega
  have hGuard : i.val+j.val+1 ∈ crossoverCapBand g ∧ i.val+1+(j.val+2) ≤ n :=
    ⟨by rw [hIndex]; exact (s 0).1.property,by simpa only [hi,hj] using hab⟩
  let p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n) := ⟨o,F,hF₀⟩
  have hp : p ∈ nativeCrossoverPathClasses T g n i.val j.val := by
    simpa only [nativeCrossoverPathClasses,hi,hj,p] using realized_path_class_membership T hg o F hF₀
  exact ⟨⟨j,⟨i,hGuard⟩,⟨p,hp⟩,⟨σ,hI⟩⟩,rfl⟩


variable {SB : SourceBundle A hc} (W₀ : WP.V5.Local.WPSource.ClassicalWPSource SB)
  (sourceLabels : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group)

/-- Incomparable actual cusp sides produce the same ordered disjoint entry on the WP lift. -/
theorem native_crossover_disjoint_candidate_on_wp_lift (hg : 1 ≤ g) (hL : L < 2 * epsilon) :
    let lift := chosenAmbientWPLift W₀ g n X
    let cuspLabels := nativeCrossoverPlanarLabelsAtLift A hc T X lift (sourceLabels X)
    ∀ (s : Fin 2 → NativeCrossoverCandidatesAtLift A hc T X lift (sourceLabels X))
      (hinj : Function.Injective s),
      ¬ (cuspLabels (s 0) ⊂ cuspLabels (s 1) ∨ cuspLabels (s 1) ⊂ cuspLabels (s 0)) →
      ∃ d : NativeCrossoverDisjointCandidatesAtLift A hc T X lift (sourceLabels X),
        d.2.2.val = nativeCrossoverPairWindow A hc T X lift (sourceLabels X) hg hL s hinj :=
  fun s h hfree => native_crossover_disjoint_candidate A hc T sourceLabels X hg hL s h hfree

/-- Nested actual cusp sides produce the same ordered path entry on the WP lift. -/
theorem native_crossover_nested_candidate_on_wp_lift (hg : 17 ≤ g) (hL : L < 2 * epsilon) :
    let lift := chosenAmbientWPLift W₀ g n X
    let cuspLabels := nativeCrossoverPlanarLabelsAtLift A hc T X lift (sourceLabels X)
    ∀ (s : Fin 2 → NativeCrossoverCandidatesAtLift A hc T X lift (sourceLabels X))
      (hinj : Function.Injective s),
      cuspLabels (s 1) ⊂ cuspLabels (s 0) →
      ∃ d : NativeCrossoverNestedCandidatesAtLift A hc T X lift (sourceLabels X),
        d.2.2.2.val = nativeCrossoverPairWindow A hc T X lift (sourceLabels X) (by omega) hL s hinj :=
  fun s h hstrict => native_crossover_nested_candidate A hc T sourceLabels X hg hL s h hstrict

end WP.V5.DenseCapCount
