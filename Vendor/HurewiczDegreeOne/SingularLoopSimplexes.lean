/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from homotopy-groups-lean at c66523531ff172d7f41913d94e56921e790a1b47.
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open CategoryTheory Simplicial Opposite Convexity
open scoped unitInterval

namespace WP.V5.Stage1.CoreGenerator.SingularLoopSpan

abbrev Sng (X : TopCat.{0}) : SSet.{0} := TopCat.toSSet.obj X

abbrev face (S : SSet.{0}) {n : ℕ} (i : Fin (n + 2))
    (s : S _⦋n + 1⦌) : S _⦋n⦌ := S.δ i s

section Faces

variable {j : ℕ}

/-- A face of the current Mathlib standard simplex, with zero weight inserted. -/
def faceMap (i : Fin (j + 2)) : StdSimplex ℝ (Fin (j + 1)) → StdSimplex ℝ (Fin (j + 2)) :=
  StdSimplex.map i.succAbove

@[simp]
theorem faceMap_coe_same (i : Fin (j + 2)) (x : StdSimplex ℝ (Fin (j + 1))) :
    (faceMap i x).weights i = 0 := by
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [Set.mem_range])

@[simp]
theorem faceMap_coe_succAbove (i : Fin (j + 2)) (x : StdSimplex ℝ (Fin (j + 1)))
    (k : Fin (j + 1)) : (faceMap i x).weights (i.succAbove k) = x.weights k :=
  Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := i)) _ _

def faceCM (i : Fin (j + 2)) :
    C(StdSimplex ℝ (Fin (j + 1)), StdSimplex ℝ (Fin (j + 2))) :=
  ⟨faceMap i, StdSimplex.continuous_map ℝ _⟩

@[simp]
theorem faceCM_apply (i : Fin (j + 2)) (x : StdSimplex ℝ (Fin (j + 1))) :
    faceCM i x = faceMap i x := rfl

/-- The original singular simplex presented as a continuous map. -/
def sngEquiv (X : TopCat.{0}) (j : ℕ) :
    Sng X _⦋j⦌ ≃ C(StdSimplex ℝ (Fin (j + 1)), X) := TopCat.toSSetObjEquiv X (op ⦋j⦌)

theorem sngEquiv_δ (X : TopCat.{0}) (i : Fin (j + 2)) (s : Sng X _⦋j + 1⦌) :
    sngEquiv X j ((Sng X).δ i s) = (sngEquiv X (j + 1) s).comp (faceCM i) := by
  ext x
  rfl

end Faces

variable {n : ℕ}

/-! ### Affine simplices in the unit interval -/

theorem affI_mem (v : Fin (n + 1) → I) (x : StdSimplex ℝ (Fin (n + 1))) :
    ∑ j, x.weights j * (v j : ℝ) ∈ I := by
  refine Set.mem_Icc.2 ⟨Finset.sum_nonneg fun j _ => mul_nonneg (x.weights_nonneg j) (v j).2.1, ?_⟩
  calc ∑ j, x.weights j * (v j : ℝ) ≤ ∑ j, x.weights j * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (v j).2.2 (x.weights_nonneg j)
    _ = 1 := by simpa using x.total_of_fintype

/-- The affine singular `n`-simplex in the unit interval taking the prescribed values `v` at the
vertices of `|Δⁿ|`. -/
def affI (v : Fin (n + 1) → I) : C(StdSimplex ℝ (Fin (n + 1)), I) where
  toFun x := ⟨∑ j, x.weights j * (v j : ℝ), affI_mem v x⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun j _ => ?_) _
    exact (StdSimplex.continuous_weights_apply ℝ j).mul continuous_const

@[simp]
theorem affI_coe (v : Fin (n + 1) → I) (x : StdSimplex ℝ (Fin (n + 1))) :
    (affI v x : ℝ) = ∑ j, x.weights j * (v j : ℝ) := rfl

/-- The `i`-th face of an affine simplex is the affine simplex on the remaining vertices. -/
theorem affI_faceMap (v : Fin (n + 2) → I) (i : Fin (n + 2)) (x : StdSimplex ℝ (Fin (n + 1))) :
    affI v (faceMap i x) = affI (v ∘ i.succAbove) x := by
  refine Subtype.ext ?_
  rw [affI_coe, affI_coe, Fin.sum_univ_succAbove (fun k => (faceMap i x).weights k * (v k : ℝ)) i]
  simp

theorem affI_comp_faceCM (v : Fin (n + 2) → I) (i : Fin (n + 2)) :
    (affI v).comp (faceCM i) = affI (v ∘ i.succAbove) :=
  ContinuousMap.ext fun x => affI_faceMap v i x

/-- An affine `0`-simplex is constant at its unique vertex value. -/
@[simp]
theorem affI_dim_zero (v : Fin 1 → I) (x : StdSimplex ℝ (Fin 1)) : affI v x = v 0 := by
  refine Subtype.ext ?_
  rw [affI_coe, Fin.sum_univ_one, show x.weights 0 = 1 by simpa using x.total_of_fintype, one_mul]

/-- The standard parametrisation of `|Δ¹|` by the unit interval. -/
def edgeParam : C(StdSimplex ℝ (Fin 2), I) := affI ![0, 1]

@[simp]
theorem edgeParam_coe (x : StdSimplex ℝ (Fin 2)) : (edgeParam x : ℝ) = x.weights 1 := by
  simp [edgeParam, Fin.sum_univ_two]

theorem sum_two (x : StdSimplex ℝ (Fin 2)) : x.weights 0 + x.weights 1 = 1 := by
  simpa [Fin.sum_univ_two] using x.total_of_fintype

/-- An affine `1`-simplex, in terms of the standard parametrisation of `|Δ¹|`. -/
theorem affI_two_coe (a b : I) (x : StdSimplex ℝ (Fin 2)) :
    (affI ![a, b] x : ℝ) = (1 - (edgeParam x : ℝ)) * a + (edgeParam x : ℝ) * b := by
  rw [affI_coe, Fin.sum_univ_two, edgeParam_coe]
  have h : x.weights 0 = 1 - x.weights 1 := by linarith [sum_two x]
  rw [h]
  simp

/-! ### Affine simplices in the square -/

/-- The affine singular `n`-simplex in the square `I × I` taking the prescribed values `v` at the
vertices of `|Δⁿ|`. -/
def affSq (v : Fin (n + 1) → I × I) : C(StdSimplex ℝ (Fin (n + 1)), I × I) where
  toFun x := (affI (fun j => (v j).1) x, affI (fun j => (v j).2) x)
  continuous_toFun := (map_continuous _).prodMk (map_continuous _)

@[simp]
theorem affSq_apply (v : Fin (n + 1) → I × I) (x : StdSimplex ℝ (Fin (n + 1))) :
    affSq v x = (affI (fun j => (v j).1) x, affI (fun j => (v j).2) x) := rfl

theorem affSq_comp_faceCM (v : Fin (n + 2) → I × I) (i : Fin (n + 2)) :
    (affSq v).comp (faceCM i) = affSq (v ∘ i.succAbove) := by
  refine ContinuousMap.ext fun x => ?_
  simp only [ContinuousMap.comp_apply, faceCM_apply, affSq_apply, affI_faceMap]
  rfl

/-! ### Vertex tuples -/

variable {α : Type*}

theorem succAbove_two_zero (a b c : α) : ![a, b, c] ∘ Fin.succAbove 0 = ![b, c] := by
  funext k; fin_cases k <;> rfl

theorem succAbove_two_one (a b c : α) : ![a, b, c] ∘ Fin.succAbove 1 = ![a, c] := by
  funext k; fin_cases k <;> rfl

theorem succAbove_two_two (a b c : α) : ![a, b, c] ∘ Fin.succAbove 2 = ![a, b] := by
  funext k; fin_cases k <;> rfl

theorem succAbove_one_zero (a b : α) : ![a, b] ∘ Fin.succAbove 0 = ![b] := by
  funext k; fin_cases k; rfl

theorem succAbove_one_one (a b : α) : ![a, b] ∘ Fin.succAbove 1 = ![a] := by
  funext k; fin_cases k; rfl

/-! ### Singular simplices from continuous maps -/

variable {X : TopCat.{0}}

/-- The singular `n`-simplex of `X` given by a continuous map out of the standard simplex. -/
def sng {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 1)), X)) : Sng X _⦋n⦌ := (sngEquiv X n).symm f

@[simp]
theorem sngEquiv_sng {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    sngEquiv X n (sng f) = f := (sngEquiv X n).apply_symm_apply f

@[simp]
theorem sng_sngEquiv {n : ℕ} (s : Sng X _⦋n⦌) : sng (sngEquiv X n s) = s :=
  (sngEquiv X n).symm_apply_apply s

theorem sng_injective {n : ℕ} {f g : C(StdSimplex ℝ (Fin (n + 1)), X)} (h : sng f = sng g) :
    f = g := by rw [← sngEquiv_sng (X := X) f, ← sngEquiv_sng (X := X) g, h]

/-- The faces of `sng f` are given by restricting `f` along the face inclusions. -/
theorem face_sng {n : ℕ} (i : Fin (n + 2)) (f : C(StdSimplex ℝ (Fin (n + 2)), X)) :
    face (Sng X) i (sng f) = sng (f.comp (faceCM i)) := by
  refine (sngEquiv X n).injective ?_
  rw [show face (Sng X) i (sng f) = (Sng X).δ i (sng f) from rfl, sngEquiv_δ, sngEquiv_sng,
    sngEquiv_sng]

/-- The singular `n`-simplex constant at a point. -/
def constSimplex (n : ℕ) (x : X) : Sng X _⦋n⦌ := sng (ContinuousMap.const _ x)

@[simp]
theorem face_constSimplex (n : ℕ) (i : Fin (n + 2)) (x : X) :
    face (Sng X) i (constSimplex (n + 1) x) = constSimplex n x := by
  rw [constSimplex, face_sng]; rfl

/-! ### Edges from paths -/

/-- The singular `1`-simplex determined by a path. -/
def pathSimplex {x y : X} (p : Path x y) : Sng X _⦋1⦌ :=
  sng (p.toContinuousMap.comp edgeParam)

theorem pathSimplex_congr {x y : X} {p q : Path x y} (h : ∀ t, p t = q t) :
    pathSimplex p = pathSimplex q := by
  rw [pathSimplex, pathSimplex]
  exact congrArg sng (ContinuousMap.ext fun z => h _)

@[simp]
theorem pathSimplex_refl (x : X) : pathSimplex (Path.refl x) = constSimplex 1 x :=
  congrArg sng (ContinuousMap.ext fun _ => rfl)

/-- The `0`-th face of the edge of a path is its endpoint. -/
@[simp]
theorem face_pathSimplex_zero {x y : X} (p : Path x y) :
    face (Sng X) 0 (pathSimplex p) = constSimplex 0 y := by
  rw [pathSimplex, face_sng]
  refine congrArg sng (ContinuousMap.ext fun z => ?_)
  show p (edgeParam (faceMap 0 z)) = y
  rw [edgeParam, affI_faceMap, succAbove_one_zero, affI_dim_zero]
  exact p.target

/-- The first face of the edge of a path is its source. -/
@[simp]
theorem face_pathSimplex_one {x y : X} (p : Path x y) :
    face (Sng X) 1 (pathSimplex p) = constSimplex 0 x := by
  rw [pathSimplex, face_sng]
  refine congrArg sng (ContinuousMap.ext fun z => ?_)
  show p (edgeParam (faceMap 1 z)) = x
  rw [edgeParam, affI_faceMap, succAbove_one_one, affI_dim_zero]
  exact p.source

/-! ### The inverse parametrisation, and the path underlying a singular `1`-simplex -/

def edgeInv : C(I, StdSimplex ℝ (Fin 2)) :=
  ⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩

theorem edgeInv_coe (t : I) (k : Fin 2) :
    (edgeInv t).weights k = ![1 - (t : ℝ), (t : ℝ)] k := by
  have he : (edgeInv t).weights 1 = (t : ℝ) := by
    change (StdSimplex.homeomorphI.symm t).weights 1 = (t : ℝ)
    rw [← StdSimplex.homeomorphI_apply_coe, Homeomorph.apply_symm_apply]
  fin_cases k
  · change (edgeInv t).weights 0 = 1 - (t : ℝ)
    linarith only [sum_two (edgeInv t), he]
  · exact he

theorem edgeParam_edgeInv (t : I) : edgeParam (edgeInv t) = t := by
  refine Subtype.ext ?_
  rw [edgeParam_coe, edgeInv_coe] <;> rfl

/-- A continuous map out of the unit interval, viewed as a path between its endpoints. -/
def toPath {Z : Type*} [TopologicalSpace Z] (f : C(I, Z)) : Path (f 0) (f 1) where
  toContinuousMap := f
  source' := rfl
  target' := rfl

@[simp]
theorem toPath_apply {Z : Type*} [TopologicalSpace Z] (f : C(I, Z)) (t : I) : toPath f t = f t :=
  rfl

/-- The continuous map `I → X` underlying a singular `1`-simplex. -/
def arc (s : Sng X _⦋1⦌) : C(I, X) := (sngEquiv X 1 s).comp edgeInv

@[simp]
theorem arc_apply (s : Sng X _⦋1⦌) (t : I) : arc s t = sngEquiv X 1 s (edgeInv t) := rfl

/-- The path underlying a singular `1`-simplex. -/
def spath (s : Sng X _⦋1⦌) : Path (arc s 0) (arc s 1) := toPath (arc s)

@[simp]
theorem spath_apply (s : Sng X _⦋1⦌) (t : I) : spath s t = arc s t := rfl

theorem arc_pathSimplex {x y : X} (p : Path x y) (t : I) : arc (pathSimplex p) t = p t := by
  rw [arc_apply, pathSimplex, sngEquiv_sng]
  exact congrArg p (edgeParam_edgeInv t)

@[simp]
theorem edgeInv_edgeParam (z : StdSimplex ℝ (Fin 2)) : edgeInv (edgeParam z) = z := by
  apply StdSimplex.ext
  ext k
  rw [edgeInv_coe, edgeParam_coe]
  fin_cases k
  · simpa using (by linarith [sum_two z] : 1 - z.weights 1 = z.weights 0)
  · simp

theorem pathSimplex_spath (s : Sng X _⦋1⦌) : pathSimplex (spath s) = s := by
  conv_rhs => rw [← sng_sngEquiv s]
  refine congrArg sng (ContinuousMap.ext fun z => ?_)
  show sngEquiv X 1 s (edgeInv (edgeParam z)) = sngEquiv X 1 s z
  rw [edgeInv_edgeParam]

/-- The point underlying a singular `0`-simplex. -/
def pt0 (v : Sng X _⦋0⦌) : X := sngEquiv X 0 v default

theorem constSimplex_pt0 (v : Sng X _⦋0⦌) : constSimplex 0 (pt0 v) = v := by
  refine (sngEquiv X 0).injective ?_
  rw [constSimplex, sngEquiv_sng]
  refine ContinuousMap.ext fun z ↦ congrArg (sngEquiv X 0 v) ?_
  change (default : StdSimplex ℝ (Fin 1)) = z
  apply StdSimplex.ext
  refine Finsupp.ext fun k ↦ ?_
  have hs (x : StdSimplex ℝ (Fin 1)) : x.weights k = 1 := by
    rw [show k = (0 : Fin 1) from Subsingleton.elim _ _]
    simpa only [Fin.sum_univ_one] using x.total_of_fintype
  rw [hs, hs]

@[simp]
theorem pt0_constSimplex (x : X) : pt0 (constSimplex 0 x) = x := by
  rw [pt0, constSimplex, sngEquiv_sng]; rfl

end WP.V5.Stage1.CoreGenerator.SingularLoopSpan

#print axioms WP.V5.Stage1.CoreGenerator.SingularLoopSpan.pathSimplex_spath
