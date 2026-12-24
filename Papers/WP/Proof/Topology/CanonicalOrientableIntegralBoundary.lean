import Papers.WP.Proof.Topology.CanonicalOrientableDegreeMaps
import Papers.WP.Proof.Topology.IntegralWindingCoordinates
import Papers.WP.Proof.Local.RankTwo.IntegralEndCoordinates

/-! Integral classes of the actual boundary circles in the standard models. -/

noncomputable section

open FundamentalGroup
open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.CanonicalOrientableEuler

namespace WP.Topology.CanonicalOrientableBoundary

open WP.V5.Local.RankTwo

/-- The actual free polygon side traversed once, from its original corner. -/
def canonicalBoundaryLoop (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (i : Fin b) :
    Path (freeArc p b i 0) (freeArc p b i 0) :=
  ⟨⟨freeArc p b i,continuous_freeArc p b i⟩,rfl,freeArc_join p b hvalid i⟩

/-- Redeclare no paths: use the given original routing to its own basepoint. -/
def routedLoopClass {X : Type} [TopologicalSpace X] {x y : X}
    (p : Path x y) (q : Path y y) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans q).trans p.symm))

private def pairWindingCharacters {G : Type} [Group G] (f₀ f₁ : G →* Multiplicative ℤ) :
    G →* Multiplicative (ℤ × ℤ) where
  toFun g := Multiplicative.ofAdd ((f₀ g).toAdd,(f₁ g).toAdd)
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul]; rfl

private abbrev Pants := Quot (OrientableRel 0 3)
abbrev canonicalPantsBase : Pants := freeArc 0 3 0 0

/-- Winding around the literal first and second free sides defines the
integral pants marking, relative to any actual paths routing their basepoints. -/
theorem canonical_pants_integral_boundary
    (e₀ : H1Marking (FundamentalGroup Pants canonicalPantsBase))
    (p : ∀ i : Fin 3, Path canonicalPantsBase (freeArc 0 3 i 0)) :
    ∃ e : H1Marking (FundamentalGroup Pants canonicalPantsBase),
      ∀ i : Fin 3, (e (Abelianization.of (routedLoopClass (p i)
        (canonicalBoundaryLoop 0 3 (Or.inr (by decide)) i)))).toAdd =
        (![ (1,0),(0,1),(-1,-1) ] : Fin 3 → ℤ × ℤ) i := by
  choose F hF using canonical_pants_boundary_degree_map
  let v : Fin 2 → Fin 3 → ℤ := ![![1,0,-1],![0,1,-1]]
  have hPoint (k : Fin 2) (i : Fin 3) : F k (freeArc 0 3 i 0) = 1 := by
    rw [hF]
    simp
  let χ (k : Fin 2) := windingCharacter (F k) (hPoint k 0)
  let f := pairWindingCharacters (χ 0) (χ 1)
  let c (i : Fin 3) := routedLoopClass (p i) (canonicalBoundaryLoop 0 3 (Or.inr (by decide)) i)
  have hEval (k : Fin 2) (i : Fin 3) : χ k (c i) = Multiplicative.ofAdd (v k i) :=
    windingCharacter_routed_loop (F k) (hPoint k 0) (hPoint k i) (p i)
      (canonicalBoundaryLoop 0 3 (Or.inr (by decide)) i) (v k i) (hF k i)
  have hPair (i : Fin 3) : (f (c i)).toAdd = (v 0 i,v 1 i) := by
    change ((χ 0 (c i)).toAdd,(χ 1 (c i)).toAdd) = _
    rw [hEval,hEval]
    rfl
  obtain ⟨e,he⟩ := h1Marking_of_detecting_characters e₀ f (c 0) (c 1)
    (hPair 0) (hPair 1)
  refine ⟨e,fun i => ?_⟩
  change (e (Abelianization.of (c i))).toAdd = _
  rw [he,hPair]
  fin_cases i <;> rfl

private abbrev Torus := Quot (OrientableRel 1 1)
abbrev canonicalTorusBase : Torus :=
  vertex 1 1 (Or.inl (by decide)) none

private def handleEdge (j : Fin 2) : Edge 1 1 :=
  if j = 0 then .a 0 else .b 0

private theorem handle_start (j : Fin 2) : start (handleEdge j) = none := by
  fin_cases j <;> rfl

private theorem handle_finish (j : Fin 2) : finish (handleEdge j) = none := by
  fin_cases j <;> rfl

private def handleLoop (j : Fin 2) : Path canonicalTorusBase canonicalTorusBase :=
  ⟨⟨arc 1 1 (handleEdge j),arc_continuous 1 1 _⟩,
    (arc_start 1 1 (Or.inl (by decide)) _).trans (congrArg _ (handle_start j)),
    (arc_finish 1 1 (Or.inl (by decide)) _).trans (congrArg _ (handle_finish j))⟩

private theorem handleLoop_formula (j : Fin 2) (t : unitInterval) :
    handleLoop j t = Quot.mk (OrientableRel 1 1)
      ((matching 1 1).arc (H 1 1 0 (Fin.castLE (by decide : 2 ≤ 4) j)) t) := by
  fin_cases j <;> rfl

/-- The actual unique free boundary of the standard one-ended torus has
zero integral class, with its loop routed along any prescribed path. -/
theorem canonical_torus_integral_boundary (e₀ : H1Marking (FundamentalGroup Torus canonicalTorusBase))
    (p : Path canonicalTorusBase (freeArc 1 1 0 0)) :
    ∃ e : H1Marking (FundamentalGroup Torus canonicalTorusBase),
      (e (Abelianization.of (routedLoopClass p
        (canonicalBoundaryLoop 1 1 (Or.inl (by decide)) 0)))).toAdd = 0 := by
  choose F hFree hF using canonical_torus_handle_degree_map
  have hHandle (k j : Fin 2) (t : unitInterval) :
      F k (handleLoop j t) = Hatcher.Circle.expMap ((if k = j then t.val else 0) : ℝ) := by
    rw [handleLoop_formula,hF]
  have hPoint (k : Fin 2) : F k canonicalTorusBase = 1 := by
    rw [←(handleLoop 0).source,hHandle]
    split_ifs <;> simp
  let χ (k : Fin 2) := windingCharacter (F k) (hPoint k)
  let f := pairWindingCharacters (χ 0) (χ 1)
  let c (j : Fin 2) := routedLoopClass (Path.refl canonicalTorusBase) (handleLoop j)
  have hEval (k j : Fin 2) : χ k (c j) = Multiplicative.ofAdd (if k = j then 1 else 0) := by
    apply windingCharacter_routed_loop (F k) (hPoint k) (hPoint k)
    intro t
    rw [hHandle]
    split_ifs <;> simp
  have hPair (j : Fin 2) : (f (c j)).toAdd =
      ((if (0 : Fin 2) = j then 1 else 0),(if (1 : Fin 2) = j then 1 else 0)) := by
    change ((χ 0 (c j)).toAdd,(χ 1 (c j)).toAdd) = _
    rw [hEval,hEval]
    rfl
  obtain ⟨e,he⟩ := h1Marking_of_detecting_characters e₀ f (c 0) (c 1)
    (by simpa using hPair 0) (by simpa using hPair 1)
  let C := routedLoopClass p (canonicalBoundaryLoop 1 1 (Or.inl (by decide)) 0)
  have hZero (k : Fin 2) : χ k C = Multiplicative.ofAdd 0 := by
    apply windingCharacter_routed_loop (F k) (hPoint k) (hFree k 0) p
    intro t
    change F k (freeArc 1 1 0 t) = Hatcher.Circle.expMap (((0 : ℤ) : ℝ) * t.val)
    simpa using hFree k t
  refine ⟨e,?_⟩
  change (e (Abelianization.of C)).toAdd = 0
  rw [he]
  change ((χ 0 C).toAdd,(χ 1 C).toAdd) = 0
  rw [hZero,hZero]
  rfl

end WP.Topology.CanonicalOrientableBoundary
