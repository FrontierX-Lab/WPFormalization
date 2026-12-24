import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverSingleton
import Papers.WP.Proof.Geometry.ActualNativeTwoCutChambers
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualSelectedCutoff

/-! The actual simultaneous short-waist cut carries the same planar
cusp sides as the two native singleton candidates. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicThin WP.RandomGeometry

section SourceCut

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} {W : ℝ} (β : Fin n ≃ ParabolicCuspClass l.group) (σ : Window B 2 W)
local notation "κ" => nativeTuple B hc l σ
local notation "hi" => nativeTuple_injective B hc l σ
local notation "hs" => nativeTuple_simple B hc l σ
local notation "hd" => nativeTuple_disjoint B hc l σ
local notation "hf" => source_lift_finite_area B.surface hc l
local notation "D" => descriptor B hc l β σ
local notation "D₁" i:max => descriptor B hc l β (keepOnlyMarkedWindow σ i)

private theorem source_cut_planar_side
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (i b : Fin 2) (hPlanar : (D₁ i).genus ((D₁ i).edgeVertex (0,b)) = 0) :
    (D).PlanarSide i ((D₁ i).cuspSet { (D₁ i).edgeVertex (0,b) }) := by
  let U := MarkedCut.nativeTwoCutSide l.group κ hi hs hd hf β i b
  have hSide := MarkedCut.nativeTwoCutSide_isSide l.group κ hi hs hd hf β hSep i b
  have hGenus := MarkedCut.nativeTwoCutSide_genus l.group κ hi hs hd hf β hSep i b
  have hCusp := MarkedCut.nativeTwoCutSide_cuspSet l.group κ hi hs hd hf β i b
  change (D).SideGenus U ((D₁ i).genus ((D₁ i).edgeVertex (0,b))) at hGenus
  rw [hPlanar] at hGenus
  exact ⟨U,hSide,hGenus,hCusp⟩


private theorem source_cut_incomparable_chambers {g : ℕ} (hg : 1≤g)
    (hgB : B.genus = g) (hnB : B.cusps = n) (hbB : B.boundaries = 0)
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (b : Fin 2 → Fin 2) (hPlanar : ∀ i, (D₁ i).genus ((D₁ i).edgeVertex (0,b i)) = 0)
    (hIncomp : ¬ ((D₁ 0).cuspSet {(D₁ 0).edgeVertex (0,b 0)} ⊂
        (D₁ 1).cuspSet {(D₁ 1).edgeVertex (0,b 1)} ∨
      (D₁ 1).cuspSet {(D₁ 1).edgeVertex (0,b 1)} ⊂
        (D₁ 0).cuspSet {(D₁ 0).edgeVertex (0,b 0)})) :
    let V (i : Fin 2) :=
      let τ := keepOnlyMarkedWindow σ i
      let F := MarkedCut.orderedCut l.group (nativeTuple B hc l τ)
      let z := nativeMarkedCutChildPoint B hc l β τ ((D₁ i).edgeVertex (0,b i))
      ambientComponentImage l.group F z
    Disjoint (V 0) (V 1) := by
  have hE := WP.V5.Stage1.OriginalMarkedCut.cut_euler B hc l κ hi hs hd β hnB hbB
  rw [hgB] at hE
  exact MarkedCut.native_two_cut_incomparable_planar_chambers_disjoint l.group κ hi hs hd hf β
    hg hE hSep b hPlanar hIncomp

end SourceCut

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

private def nativeCrossoverPlanarSideSign (s : C) : Fin 2 :=
  (native_crossover_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) s).2.choose

/-- Literal labelled cusps in the planar chamber of a native cap. -/
def nativeCrossoverPlanarLabels (s : C) : Finset (Fin n) :=
  let D := descriptor B (hc g n X) l (β X) s.2.2.val
  D.cuspSet {D.edgeVertex (0,nativeCrossoverPlanarSideSign A hc T β X s)}

theorem native_crossover_planar_labels_card (s : C) :
    (nativeCrossoverPlanarLabels A hc T β X s).card = s.1.val+2 :=
  (native_crossover_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) s).2.choose_spec.2.2

/-- Both candidate sides survive under their simultaneous native cut, with
the exact original cusp label subsets transported through physical coarsening. -/
theorem native_crossover_pair_planar_sides (hg : 1 ≤ g) (hL : L < 2*epsilon)
    (s : Fin 2 → C) (hinj : Function.Injective s) :
    let σ := nativeCrossoverPairWindow A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL s hinj
    let D := descriptor B (hc g n X) l (β X) σ
    ∀ i, D.PlanarSide i (nativeCrossoverPlanarLabels A hc T β X (s i)) := by
  intro σ D
  let D₁ (i : Fin 2) := descriptor B (hc g n X) l (β X) (keepOnlyMarkedWindow σ i)
  have he (i : Fin 2) : keepOnlyMarkedWindow σ i = (s i).2.2.val :=
    native_crossover_pair_window_own_singleton A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL s hinj i
  have hSep (i : Fin 2) : (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1) := by
    dsimp only [D₁]
    rw [he i]
    exact (native_crossover_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) (s i)).1
  intro i
  let b := nativeCrossoverPlanarSideSign A hc T β X (s i)
  have hGenus : (D₁ i).genus ((D₁ i).edgeVertex (0,b)) = 0 := by
    dsimp only [D₁]
    rw [he i]
    exact (native_crossover_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) (s i)).2.choose_spec.1
  have h := source_cut_planar_side B (hc g n X) l (β X) σ hSep i b hGenus
  change D.PlanarSide i ((descriptor B (hc g n X) l (β X) (s i).2.2.val).cuspSet
    { (descriptor B (hc g n X) l (β X) (s i).2.2.val).edgeVertex (0,b) })
  rw [← he i]
  exact h


/-- Canonical actual component label of the native candidate's planar chamber. -/
def nativeCrossoverPlanarVertex (s : C) :
    Fin (descriptor B (hc g n X) l (β X) s.2.2.val).components :=
  (descriptor B (hc g n X) l (β X) s.2.2.val).edgeVertex
    (0,nativeCrossoverPlanarSideSign A hc T β X s)

def nativeCrossoverPlanarVertexAtLift
    (lift : SL2Lift (sourceDeck (BorderedGeometry.surface B)))
    (labels : Fin n ≃ ParabolicCuspClass lift.group)
    (s : NativeCrossoverCandidatesAtLift A hc T X lift labels) :
    Fin (descriptor B (hc g n X) lift labels s.2.2.val).components :=
  (descriptor B (hc g n X) lift labels s.2.2.val).edgeVertex
    (0, (native_crossover_singleton_shape A hc T X lift labels s).2.choose)

def nativeCrossoverPlanarLabelsAtLift
    (lift : SL2Lift (sourceDeck (BorderedGeometry.surface B)))
    (labels : Fin n ≃ ParabolicCuspClass lift.group)
    (s : NativeCrossoverCandidatesAtLift A hc T X lift labels) : Finset (Fin n) :=
  let D := descriptor B (hc g n X) lift labels s.2.2.val
  D.cuspSet {nativeCrossoverPlanarVertexAtLift A hc T X lift labels s}

/-- The exact planar shape used in the P.2 area and variational budget. -/
theorem native_crossover_planar_vertex_shape (s : C) :
    let D := descriptor B (hc g n X) l (β X) s.2.2.val
    let d := nativeCrossoverPlanarVertex A hc T β X s
    D.genus d = 0 ∧ D.boundaryCount d = s.1.val+3 :=
  ⟨(native_crossover_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) s).2.choose_spec.1,
    (native_crossover_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) s).2.choose_spec.2.1⟩

local instance : DiscreteTopology (l).group := chosenSourceLift_discrete (BorderedGeometry.surface B)
local instance : IsCancelSMul (l).group ℍ := chosenSourceLift_free (BorderedGeometry.surface B)

/-- Literal open cap chamber on the same sampled parent used by the
native catalogue and the marked screen. -/
def nativeCrossoverCapChamber (s : C) : Set (OrbitSurface (l).group) :=
  let τ := s.2.2.val
  let F := MarkedCut.orderedCut (l).group (nativeTuple B (hc g n X) l τ)
  let z := nativeMarkedCutChildPoint B (hc g n X) l (β X) τ (nativeCrossoverPlanarVertex A hc T β X s)
  ambientComponentImage (l).group F z

/-- The actual cap chamber with its coherent lift and labels displayed. -/
def nativeCrossoverCapChamberAtLift
    (lift : SL2Lift (sourceDeck (BorderedGeometry.surface B)))
    (labels : Fin n ≃ ParabolicCuspClass lift.group)
    (s : NativeCrossoverCandidatesAtLift A hc T X lift labels) : Set (OrbitSurface lift.group) :=
  letI := source_lift_discrete (BorderedGeometry.surface B) lift
  letI := source_lift_free (BorderedGeometry.surface B) lift
  let τ := s.2.2.val
  let F := MarkedCut.orderedCut lift.group (nativeTuple B (hc g n X) lift τ)
  let z := nativeMarkedCutChildPoint B (hc g n X) lift labels τ
    (nativeCrossoverPlanarVertexAtLift A hc T X lift labels s)
  ambientComponentImage lift.group F z

/-- The cap chambers retained after deleting nested pairs really are
disjoint in the original surface. The singleton cuts and their selected
points are exactly those used by the P.3 screen. -/
theorem native_crossover_cap_chambers_disjoint (hg : 1≤g) (hL : L < 2*epsilon)
    (s t : C) (hst : s ≠ t)
    (hIncomp : ¬ (nativeCrossoverPlanarLabels A hc T β X s ⊂ nativeCrossoverPlanarLabels A hc T β X t ∨
      nativeCrossoverPlanarLabels A hc T β X t ⊂ nativeCrossoverPlanarLabels A hc T β X s)) :
    Disjoint (nativeCrossoverCapChamber A hc T β X s) (nativeCrossoverCapChamber A hc T β X t) := by
  let u : Fin 2 → C := ![s,t]
  have hu : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hst h).elim
    · exact (hst h.symm).elim
    · rfl
  let σ := nativeCrossoverPairWindow A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL u hu
  let τ (i : Fin 2) := keepOnlyMarkedWindow σ i
  let Q (_i : Fin 2) (ω : Window B 1 L) := descriptor B (hc g n X) l (β X) ω
  let b (i : Fin 2) := nativeCrossoverPlanarSideSign A hc T β X (u i)
  have he (i : Fin 2) : τ i = (u i).2.2.val :=
    native_crossover_pair_window_own_singleton A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL u hu i
  have hSep (i : Fin 2) : (Q i (τ i)).edgeVertex (0,0) ≠ (Q i (τ i)).edgeVertex (0,1) := by
    rw [he i]
    exact (native_crossover_singleton_shape A hc T X (chosenSourceLift (A.model g n X).surface) (β X) (u i)).1
  have hP (i : Fin 2) : (Q i (τ i)).genus ((Q i (τ i)).edgeVertex (0,b i)) = 0 := by
    rw [he i]
    exact (native_crossover_planar_vertex_shape A hc T β X (u i)).1
  have hC (i : Fin 2) : (Q i (τ i)).cuspSet {(Q i (τ i)).edgeVertex (0,b i)} =
      nativeCrossoverPlanarLabels A hc T β X (u i) := by
    rw [he i]
    rfl
  have hN : ¬ ((Q 0 (τ 0)).cuspSet {(Q 0 (τ 0)).edgeVertex (0,b 0)} ⊂
        (Q 1 (τ 1)).cuspSet {(Q 1 (τ 1)).edgeVertex (0,b 1)} ∨
      (Q 1 (τ 1)).cuspSet {(Q 1 (τ 1)).edgeVertex (0,b 1)} ⊂
        (Q 0 (τ 0)).cuspSet {(Q 0 (τ 0)).edgeVertex (0,b 0)}) := by
    rw [hC 0,hC 1]
    exact hIncomp
  have h := source_cut_incomparable_chambers B (hc g n X) l (β X) σ hg
    (A.topology g n X).1 (A.topology g n X).2 (A.cusped g n X) hSep b hP hN
  let V (i : Fin 2) (ω : Window B 1 L) :=
    let F := MarkedCut.orderedCut (l).group (nativeTuple B (hc g n X) l ω)
    let z := nativeMarkedCutChildPoint B (hc g n X) l (β X) ω ((Q i ω).edgeVertex (0,b i))
    ambientComponentImage (l).group F z
  change Disjoint (V 0 (τ 0)) (V 1 (τ 1)) at h
  rw [he 0,he 1] at h
  exact h


/-- Distinct short native caps have disjoint actual open interiors exactly
when their original planar cusp blocks are disjoint. -/
theorem native_crossover_cap_chambers_disjoint_iff (hg : 1≤g) (hL : L < 2*epsilon)
    (s t : C) (hst : s ≠ t) :
    Disjoint (nativeCrossoverCapChamber A hc T β X s) (nativeCrossoverCapChamber A hc T β X t) ↔
      Disjoint (nativeCrossoverPlanarLabels A hc T β X s) (nativeCrossoverPlanarLabels A hc T β X t) := by
  let u : Fin 2 → C := ![s,t]
  have hu : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hst h).elim
    · exact (hst h.symm).elim
    · rfl
  let σ := nativeCrossoverPairWindow A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL u hu
  let τ (i : Fin 2) := keepOnlyMarkedWindow σ i
  let b (i : Fin 2) := nativeCrossoverPlanarSideSign A hc T β X (u i)
  let D (ω : Window B 1 L) := descriptor B (hc g n X) l (β X) ω
  let V (i : Fin 2) (ω : Window B 1 L) :=
    let F := MarkedCut.orderedCut (l).group (nativeTuple B (hc g n X) l ω)
    let z := nativeMarkedCutChildPoint B (hc g n X) l (β X) ω ((D ω).edgeVertex (0,b i))
    ambientComponentImage (l).group F z
  have he (i : Fin 2) : τ i = (u i).2.2.val :=
    native_crossover_pair_window_own_singleton A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg hL u hu i
  constructor
  · intro hDis
    apply Finset.disjoint_left.mpr
    intro j hj₀ hj₁
    have hJ (i : Fin 2) : j ∈ nativeCrossoverPlanarLabels A hc T β X (u i) := by
      fin_cases i
      · exact hj₀
      · exact hj₁
    have hC (i : Fin 2) : (D (τ i)).cuspVertex j = (D (τ i)).edgeVertex (0,b i) := by
      have h := hJ i
      change j ∈ (D (u i).2.2.val).cuspSet {(D (u i).2.2.val).edgeVertex (0,b i)} at h
      rw [←he i] at h
      simpa only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using h
    let κ := nativeTuple B (hc g n X) l σ
    let hi := nativeTuple_injective B (hc g n X) l σ
    let hs := nativeTuple_simple B (hc g n X) l σ
    let hd := nativeTuple_disjoint B (hc g n X) l σ
    let hf := source_lift_finite_area (BorderedGeometry.surface B) (hc g n X) l
    have h := MarkedCut.native_two_cut_chambers_overlap_of_shared_cusp (l).group κ hi hs hd hf
      (β X) b j hC
    change ¬ Disjoint (V 0 (τ 0)) (V 1 (τ 1)) at h
    rw [he 0,he 1] at h
    exact h hDis
  · intro hDis
    apply native_crossover_cap_chambers_disjoint A hc T β X hg hL s t hst
    have hNon (q : C) : (nativeCrossoverPlanarLabels A hc T β X q).Nonempty :=
      Finset.card_pos.mp (by rw [native_crossover_planar_labels_card]; omega)
    rintro (h | h)
    · obtain ⟨j,hj⟩ := hNon s
      exact Finset.disjoint_left.mp hDis hj ((Finset.ssubset_iff_subset_ne.mp h).1 hj)
    · obtain ⟨j,hj⟩ := hNon t
      exact Finset.disjoint_left.mp hDis ((Finset.ssubset_iff_subset_ne.mp h).1 hj) hj


variable {SB : SourceBundle A hc} (W₀ : WP.V5.Local.WPSource.ClassicalWPSource SB)
  (sourceLabels : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group)

/-- The same coarsening and cusp-label transport for the original WP lift. -/
theorem native_crossover_pair_planar_sides_on_wp_lift (hg : 1 ≤ g) (hL : L < 2 * epsilon) :
    let lift := chosenAmbientWPLift W₀ g n X
    ∀ (s : Fin 2 → NativeCrossoverCandidatesAtLift A hc T X lift (sourceLabels X))
      (hinj : Function.Injective s),
      let σ := nativeCrossoverPairWindow A hc T X lift (sourceLabels X) hg hL s hinj
      let D := descriptor B (hc g n X) lift (sourceLabels X) σ
      ∀ i, D.PlanarSide i (nativeCrossoverPlanarLabelsAtLift A hc T X lift (sourceLabels X) (s i)) :=
  fun s h => native_crossover_pair_planar_sides A hc T sourceLabels X hg hL s h

end WP.V5.DenseCapCount
