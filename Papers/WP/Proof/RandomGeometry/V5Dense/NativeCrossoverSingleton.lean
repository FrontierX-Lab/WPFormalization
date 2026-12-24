import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverCapMeans
import Papers.WP.Proof.Geometry.ActualNativeTwoCutPath
import Papers.WP.Proof.Geometry.ShortPrimitiveDisjoint
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Trace

/-! At positive genus the original finite cubic candidate list is a list
of distinct actual waist curves. Its own singleton cut carries the
original planar side and label block. -/

noncomputable section
set_option autoImplicit false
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

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (X : G.Moduli g n (fun _ => 0))
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
  (labels : Fin n ≃ ParabolicCuspClass l.group)

local notation "B" => A.model g n X
local notation "C" => NativeCrossoverCandidatesAtLift A hc T X l labels
local notation "L" => crossoverCapLength g

/-- Distinct native entries use distinct physical primitive classes even
across different sizes in the cubic band. -/
theorem native_crossover_waist_injective (hg : 1 ≤ g) :
    Function.Injective (fun s : C => s.2.2.val.val 0) := by
  rintro ⟨j,o,⟨σ,hσ⟩⟩ ⟨k,p,⟨τ,hτ⟩⟩ h
  have hστ : σ = τ := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    exact h
  subst τ
  let I := hσ.some.symm.trans hτ.some
  let a := originalCapOrbitChild T o
  let b := originalCapOrbitChild T p
  have hb : I.vertexEquiv a = b := original_cap_orbit_child_unique T hg p _ (
    (I.genus_eq a).trans (original_cap_orbit_child_genus T o))
  have hNum := I.boundaryCount_eq a
  rw [hb,original_cap_orbit_child_boundary_count T o,original_cap_orbit_child_boundary_count T p] at hNum
  have hj : j = k := by apply Subtype.ext; omega
  subst k
  have ho : o = p := Subtype.ext (T.cut_classifies o.val p.val ⟨I⟩)
  subst p
  rfl

/-- A native singleton candidate records the actual planar side and its
cusp labels, for any waist width. -/
theorem native_planar_singleton_shape {k : ℕ} {W : ℝ}
    (s : NativePlanarStarCandidatesAtLift A hc T W X (fun _ : Fin 1 => k) l labels) :
    let D := descriptor B (hc g n X) l labels s.2.val
    D.edgeVertex (0,0) ≠ D.edgeVertex (0,1) ∧
      ∃ b : Fin 2, D.genus (D.edgeVertex (0,b)) = 0 ∧
        D.boundaryCount (D.edgeVertex (0,b)) = k+1 ∧
        (D.cuspSet {D.edgeVertex (0,b)}).card = k := by
  let f := generalPlanarOrbitLabel T s.1
  let D₀ := generalPlanarStarCut g n 1 (fun _ => k) f
  let D := descriptor B (hc g n X) l labels s.2.val
  let I : D₀.Isomorphism D := (generalPlanarOrbitLabelIso T s.1).trans s.2.property.some.symm
  let b (j : Fin 2) := if I.flip 0 then j.rev else j
  have hb (j : Fin 2) : D.edgeVertex (0,b j) = I.vertexEquiv (D₀.edgeVertex (0,j)) :=
    (I.edge_eq 0 j).symm
  let root : Fin D₀.components := ⟨0,by change 0 < 2; decide⟩
  let cap : Fin D₀.components := ⟨1,by change 1 < 2; decide⟩
  have hRoot : D₀.edgeVertex (0,0) = root := rfl
  have hCap : D₀.edgeVertex (0,1) = cap := rfl
  have hDistinct : D.edgeVertex (0,b 0) ≠ D.edgeVertex (0,b 1) := by
    rw [hb 0,hb 1,hRoot,hCap]
    exact I.vertexEquiv.injective.ne (fun h => by
      have hVal : (0:ℕ) = 1 := congrArg Fin.val h
      omega)
  have hg : D.genus (D.edgeVertex (0,b 1)) = 0 := by
    rw [hb 1,hCap,I.genus_eq]
    rfl
  have hbc : D.boundaryCount (D.edgeVertex (0,b 1)) = k+1 := by
    rw [hb 1,hCap,←I.boundaryCount_eq]
    exact generalPlanarStarCut_leaf_boundaryCount g n 1 (fun _=>k) f 0
  have hC : D.cuspSet {D.edgeVertex (0,b 1)} = f.labelSet 0 := by
    ext j
    simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_singleton,hb 1,hCap,←I.cusp_eq,I.vertexEquiv.injective.eq_iff]
    exact (generalPlanarStarCut_cusp_leaf_iff g n 1 (fun _=>k) f 0 j).trans (f.mem_labelSet 0 j).symm
  refine ⟨?_,b 1,hg,hbc,?_⟩
  · cases h : I.flip 0 <;> simpa [b,h,ne_comm] using hDistinct
  · rw [hC,f.labelSet_card]

/-- The exact original planar side of the physical singleton cut and the
ordinary two distinct side incidences determined by its geometry. -/
theorem native_crossover_singleton_shape (s : C) :
    let D := descriptor B (hc g n X) l labels s.2.2.val
    D.edgeVertex (0,0) ≠ D.edgeVertex (0,1) ∧
      ∃ b : Fin 2, D.genus (D.edgeVertex (0,b)) = 0 ∧
        D.boundaryCount (D.edgeVertex (0,b)) = s.1.val+3 ∧
        (D.cuspSet {D.edgeVertex (0,b)}).card = s.1.val+2 :=
  native_planar_singleton_shape A hc T X l labels s.2

/-- The actual simultaneous window for distinct entries. Short native
curves are proved disjoint on the original same surface. -/
def nativeCrossoverWindowAtLift {r : ℕ} (hg : 1 ≤ g) (hL : L < 2*epsilon)
    (s : Fin r → C) (hs : Function.Injective s) : Window B r L := by
  let γ i := (s i).2.2.val.val 0
  have hγ : Function.Injective γ := (native_crossover_waist_injective A hc T X l labels hg).comp hs
  refine ⟨γ,hγ,fun i => (s i).2.2.val.property.2.1 0,?_,fun i => (s i).2.2.val.property.2.2.2 0⟩
  intro i j hij
  let := source_lift_discrete (BorderedGeometry.surface B) l
  let := source_lift_free (BorderedGeometry.surface B) l
  let e := primitiveEquiv (BorderedGeometry.surface B) (hc g n X) (BorderedGeometry.curves B) l
  have hLength (i : Fin r) : Classes.length (l).group (e (γ i)) < 2*epsilon := by
    rw [primitiveEquiv_length]
    exact ((s i).2.2.val.property.2.2.2 0).trans_lt hL
  exact (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_disjoint_iff (BorderedGeometry.surface B) (hc g n X)
    (BorderedGeometry.curves B) l (γ i) (γ j)).mp (short_classes_traces_disjoint (l).group
      (e (γ i)) (e (γ j)) (hLength i) (hLength j) (e.injective.ne (hγ.ne hij)))

abbrev nativeCrossoverPairWindow (hg : 1 ≤ g) (hL : L < 2*epsilon)
    (s : Fin 2 → C) (hs : Function.Injective s) : Window B 2 L :=
  nativeCrossoverWindowAtLift A hc T X l labels hg hL s hs

/-- The actual ordered singleton window is the one selected by the
original same-parent candidate. -/
def keepOnlyMarkedWindow {B₀ : BorderedGeometry.{u,v}} {W : ℝ}
    (σ : Window B₀ 2 W) (i : Fin 2) : Window B₀ 1 W :=
  let ι := MarkedCut.keepOnlyIndex i
  ⟨σ.val ∘ ι, σ.property.1.comp ι.injective,
    (fun j => σ.property.2.1 (ι j)),
    (fun j k hjk => σ.property.2.2.1 (ι j) (ι k) (ι.injective.ne hjk)),
    (fun j => σ.property.2.2.2 (ι j))⟩

theorem native_crossover_pair_window_own_singleton (hg : 1 ≤ g) (hL : L < 2*epsilon)
    (s : Fin 2 → C) (hs : Function.Injective s) (i : Fin 2) :
    keepOnlyMarkedWindow (nativeCrossoverPairWindow A hc T X l labels hg hL s hs) i =
      (s i).2.2.val := by
  apply Subtype.ext
  funext j
  rw [Fin.eq_zero j]
  rfl

/-- Read the window with the source's canonical choice of coherent lift. -/
abbrev nativeCrossoverWindow
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
    (Y : G.Moduli g n (fun _ => 0)) {r : ℕ} (hg : 1 ≤ g) (hL : L < 2 * epsilon)
    (s : Fin r → NativeCrossoverCandidates A hc T β Y) (hs : Function.Injective s) :
    Window (A.model g n Y) r L :=
  nativeCrossoverWindowAtLift A hc T Y (chosenSourceLift (A.model g n Y).surface) (β Y) hg hL s hs

end WP.V5.DenseCapCount
