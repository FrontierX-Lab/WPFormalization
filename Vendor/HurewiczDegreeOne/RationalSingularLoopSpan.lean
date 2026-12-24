/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The loop and correction constructions are adapted from the degree-one Hurewicz
proof at homotopy-groups-lean revision c66523531ff172d7f41913d94e56921e790a1b47.
-/
module

public import Vendor.HurewiczDegreeOne.SingularLoopBoundaries
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Group.TypeTags.Hom

@[expose] public section

noncomputable section

open CategoryTheory Limits Simplicial Opposite Convexity
open scoped unitInterval

namespace WP.V5.Stage1.CoreGenerator.SingularLoopSpan

variable {X : TopCat.{0}}

abbrev H1 (X : TopCat.{0}) := (CsingSSet (Sng X)).homology 1
abbrev degreeOneModel (X : TopCat.{0}) := (CsingSSet (Sng X)).sc' 2 1 0
abbrev oneCycles (X : TopCat.{0}) := LinearMap.ker (degreeOneModel X).g.hom

theorem mem_oneCycles_iff (a : (CsingSSet (Sng X)).X 1) :
    a ∈ oneCycles X ↔ (CsingSSet (Sng X)).d 1 0 a = 0 := by
  change ((CsingSSet (Sng X)).d 1 0).hom a = 0 ↔ _
  rfl

def makeCycle (a : (CsingSSet (Sng X)).X 1) (ha : (CsingSSet (Sng X)).d 1 0 a = 0) : oneCycles X :=
  ⟨a, (mem_oneCycles_iff a).mpr ha⟩

/-- Identify the explicit quotient of cycles by boundaries with the original
Mathlib singular homology object. -/
def quotientClassIso (X : TopCat.{0}) : (degreeOneModel X).moduleCatLeftHomologyData.H ≅ H1 X :=
  (degreeOneModel X).moduleCatHomologyIso.symm ≪≫
    ((CsingSSet (Sng X)).homologyIsoSc' 2 1 0 (by simp) (by simp)).symm

/-- The quotient projection of the actual rational singular homology complex. -/
def oneClassMap (X : TopCat.{0}) : oneCycles X →ₗ[ℚ] H1 X :=
  (quotientClassIso X).hom.hom.comp (degreeOneModel X).moduleCatLeftHomologyData.π.hom

def h1mk (a : (CsingSSet (Sng X)).X 1) (ha : (CsingSSet (Sng X)).d 1 0 a = 0) : H1 X :=
  oneClassMap X (makeCycle a ha)

theorem h1mk_congr {a b : (CsingSSet (Sng X)).X 1} (ha : (CsingSSet (Sng X)).d 1 0 a = 0)
    (hb : (CsingSSet (Sng X)).d 1 0 b = 0) (h : a = b) : h1mk a ha = h1mk b hb := by
  subst h; rfl

theorem h1mk_add (a b : (CsingSSet (Sng X)).X 1) (ha : (CsingSSet (Sng X)).d 1 0 a = 0)
    (hb : (CsingSSet (Sng X)).d 1 0 b = 0)
    (hab : (CsingSSet (Sng X)).d 1 0 (a + b) = 0) :
    h1mk (a + b) hab = h1mk a ha + h1mk b hb :=
  map_add (oneClassMap X) (makeCycle a ha) (makeCycle b hb)

theorem h1mk_sub (a b : (CsingSSet (Sng X)).X 1) (ha : (CsingSSet (Sng X)).d 1 0 a = 0)
    (hb : (CsingSSet (Sng X)).d 1 0 b = 0)
    (hab : (CsingSSet (Sng X)).d 1 0 (a - b) = 0) :
    h1mk (a - b) hab = h1mk a ha - h1mk b hb :=
  map_sub (oneClassMap X) (makeCycle a ha) (makeCycle b hb)

theorem h1mk_eq_zero_of_boundary (a : (CsingSSet (Sng X)).X 1)
    (ha : (CsingSSet (Sng X)).d 1 0 a = 0) (hb : a ∈ bdyOne X) : h1mk a ha = 0 := by
  let S := degreeOneModel X
  obtain ⟨b, hb⟩ := hb
  let bOne : S.X₁ := by
    change (CsingSSet (Sng X)).X 2
    exact b
  have hq : makeCycle a ha ∈ LinearMap.range S.moduleCatToCycles := by
    refine ⟨bOne, Subtype.ext ?_⟩
    simp only [ShortComplex.moduleCatToCycles, makeCycle]
    change ((CsingSSet (Sng X)).d 2 1).hom b = a
    exact hb
  change (quotientClassIso X).hom.hom ((LinearMap.range S.moduleCatToCycles).mkQ (makeCycle a ha)) = 0
  have h0 : (LinearMap.range S.moduleCatToCycles).mkQ (makeCycle a ha) = 0 := by
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hq
  rw [h0]
  exact (quotientClassIso X).hom.hom.map_zero

theorem h1mk_eq_of_sub_mem {a b : (CsingSSet (Sng X)).X 1}
    (ha : (CsingSSet (Sng X)).d 1 0 a = 0) (hb : (CsingSSet (Sng X)).d 1 0 b = 0)
    (h : a - b ∈ bdyOne X) : h1mk a ha = h1mk b hb := by
  have hab : (CsingSSet (Sng X)).d 1 0 (a - b) = 0 := by rw [map_sub, ha, hb, sub_zero]
  rw [← sub_eq_zero, ← h1mk_sub a b ha hb hab]
  exact h1mk_eq_zero_of_boundary _ hab h

theorem h1mk_surjective (z : H1 X) :
    ∃ (a : (CsingSSet (Sng X)).X 1) (ha : (CsingSSet (Sng X)).d 1 0 a = 0), h1mk a ha = z := by
  let S := degreeOneModel X
  have hsurj : Function.Surjective (oneClassMap X) := by
    change Function.Surjective ((quotientClassIso X).hom.hom.comp
      (LinearMap.range S.moduleCatToCycles).mkQ)
    exact ((ModuleCat.epi_iff_surjective (quotientClassIso X).hom).mp inferInstance).comp
      (Submodule.mkQ_surjective _)
  obtain ⟨⟨a, ha⟩, rfl⟩ := hsurj z
  exact ⟨a, (mem_oneCycles_iff a).mp ha, rfl⟩

/-- The unique rational linear map out of the coefficient module sending one to `a`. -/
def qHom {M : ModuleCat.{0} ℚ} (a : M) : Q ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M a)

@[simp] theorem qHom_one {M : ModuleCat.{0} ℚ} (a : M) : qHom a (1 : ℚ) = a := by
  simp [qHom]

theorem qHom_ext {M : ModuleCat.{0} ℚ} {f g : Q ⟶ M} (h : f (1 : ℚ) = g (1 : ℚ)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  calc
    f.hom r = r • f.hom (1 : ℚ) := by simpa using f.hom.map_smul r (1 : ℚ)
    _ = r • g.hom (1 : ℚ) := by rw [show f.hom 1 = g.hom 1 from h]
    _ = g.hom r := by simpa using (g.hom.map_smul r (1 : ℚ)).symm

/-- A linear map on singular chains specified by its values on simplex generators. -/
def ccDesc {S : SSet.{0}} {M : ModuleCat.{0} ℚ} {n : ℕ} (g : S _⦋n⦌ → M) :
    (CsingSSet S).X n ⟶ M := Sigma.desc fun s ↦ qHom (g s)

@[simp] theorem ccDesc_gen {S : SSet.{0}} {M : ModuleCat.{0} ℚ} {n : ℕ}
    (g : S _⦋n⦌ → M) (s : S _⦋n⦌) : ccDesc g (gen s) = g s := by
  change (S.ιChainComplex s ≫ Sigma.desc (fun s ↦ qHom (g s))) (1 : ℚ) = g s
  rw [SSet.ιChainComplex, Sigma.ι_comp_desc, qHom_one]

theorem chainComplexX_hom_ext {S : SSet.{0}} {M : ModuleCat.{0} ℚ} {n : ℕ}
    {f g : (CsingSSet S).X n ⟶ M} (h : ∀ s : S _⦋n⦌, f (gen s) = g (gen s)) : f = g :=
  SSet.chainComplex_hom_ext fun s ↦ qHom_ext (h s)

/-- The boundary of a singular `1`-simplex. -/
theorem d_gen_one (s : Sng X _⦋1⦌) :
    (CsingSSet (Sng X)).d 1 0 (gen s) =
      gen (face (Sng X) 0 s) - gen (face (Sng X) 1 s) := by
  rw [d_gen, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-! ### The Hurewicz homomorphism -/

variable (w : X)

/-- The homology class of a loop at the basepoint. -/
def loopH (γ : Path w w) : (CsingSSet (Sng X)).homology 1 := h1mk (edge γ) (d_edge_loop γ)

theorem loopH_congr {γ δ : Path w w} (h : γ.Homotopic δ) : loopH w γ = loopH w δ :=
  h1mk_eq_of_sub_mem _ _ (edge_sub_mem_of_homotopic h)

theorem loopH_refl : loopH w (Path.refl w) = 0 :=
  h1mk_eq_zero_of_boundary _ _ (edge_refl_mem w)

theorem loopH_trans (α β : Path w w) : loopH w (α.trans β) = loopH w α + loopH w β := by
  have hcyc : (CsingSSet (Sng X)).d 1 0 (edge α + edge β) = 0 := by
    rw [map_add, d_edge_loop, d_edge_loop, add_zero]
  rw [loopH, h1mk_eq_of_sub_mem (d_edge_loop (α.trans β)) hcyc (edge_trans_sub_mem α β),
    h1mk_add (edge α) (edge β) (d_edge_loop α) (d_edge_loop β) hcyc]
  rfl

/-- The Hurewicz map on homotopy classes of loops. -/
def loopHQ : FundamentalGroup X w → (CsingSSet (Sng X)).homology 1 :=
  Quotient.lift (loopH w) fun _ _ h => loopH_congr w h

@[simp]
theorem loopHQ_mk (γ : Path w w) : loopHQ w (Path.Homotopic.Quotient.mk γ) = loopH w γ := rfl

theorem loopHQ_one : loopHQ w (1 : FundamentalGroup X w) = 0 := by
  rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl, loopHQ_mk, loopH_refl]

theorem loopHQ_mul (P Q : FundamentalGroup X w) :
    loopHQ w (P * Q) = loopHQ w P + loopHQ w Q := by
  induction P using Path.Homotopic.Quotient.ind with
  | mk α =>
    induction Q using Path.Homotopic.Quotient.ind with
    | mk β =>
      rw [FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans, loopHQ_mk, loopHQ_mk,
        loopHQ_mk, loopH_trans, add_comm]

/-- The Hurewicz homomorphism `π₁(X, w) → H₁(X; ℚ)`. -/
def hurewiczMonoidHom :
    FundamentalGroup X w →* Multiplicative ((CsingSSet (Sng X)).homology 1) where
  toFun P := Multiplicative.ofAdd (loopHQ w P)
  map_one' := congrArg Multiplicative.ofAdd (loopHQ_one w)
  map_mul' P Q := congrArg Multiplicative.ofAdd (loopHQ_mul w P Q)

theorem faceMap_zero_default_two (z : StdSimplex ℝ (Fin 1)) :
    faceMap (0 : Fin 2) z = edgeInv 1 := by
  have hz : z = StdSimplex.single 0 := by
    apply StdSimplex.ext
    refine Finsupp.ext fun k ↦ ?_
    rw [show k = (0 : Fin 1) from Subsingleton.elim _ _]
    simpa only [Fin.sum_univ_one, StdSimplex.weights_single, Finsupp.single_eq_same] using
      z.total_of_fintype
  rw [hz, faceMap, StdSimplex.map_single]
  change StdSimplex.single ((0 : Fin 2).succAbove (0 : Fin 1)) = StdSimplex.homeomorphI.symm 1
  rw [StdSimplex.homeomorphI_symm_one]
  rfl

theorem faceMap_one_default_two (z : StdSimplex ℝ (Fin 1)) :
    faceMap (1 : Fin 2) z = edgeInv 0 := by
  have hz : z = StdSimplex.single 0 := by
    apply StdSimplex.ext
    refine Finsupp.ext fun k ↦ ?_
    rw [show k = (0 : Fin 1) from Subsingleton.elim _ _]
    simpa only [Fin.sum_univ_one, StdSimplex.weights_single, Finsupp.single_eq_same] using
      z.total_of_fintype
  rw [hz, faceMap, StdSimplex.map_single]
  change StdSimplex.single ((1 : Fin 2).succAbove (0 : Fin 1)) = StdSimplex.homeomorphI.symm 0
  rw [StdSimplex.homeomorphI_symm_zero]
  rfl

theorem face_zero_eq (s : Sng X _⦋1⦌) :
    face (Sng X) 0 s = constSimplex 0 (arc s 1) := by
  conv_lhs => rw [← sng_sngEquiv s]
  rw [face_sng, constSimplex]
  refine congrArg sng (ContinuousMap.ext fun z => ?_)
  show sngEquiv X 1 s (faceMap 0 z) = sngEquiv X 1 s (edgeInv 1)
  rw [faceMap_zero_default_two]

theorem face_one_eq (s : Sng X _⦋1⦌) :
    face (Sng X) 1 s = constSimplex 0 (arc s 0) := by
  conv_lhs => rw [← sng_sngEquiv s]
  rw [face_sng, constSimplex]
  refine congrArg sng (ContinuousMap.ext fun z => ?_)
  show sngEquiv X 1 s (faceMap 1 z) = sngEquiv X 1 s (edgeInv 0)
  rw [faceMap_one_default_two]

variable [PathConnectedSpace X]

def conn (w x : X) : Path w x := PathConnectedSpace.somePath w x

def connLoop {x y : X} (p : Path x y) : Path w w :=
  ((conn w x).trans p).trans (conn w y).symm

omit [PathConnectedSpace X] in
theorem edge_spath (s : Sng X _⦋1⦌) : edge (spath s) = gen s := by
  rw [edge, pathSimplex_spath]

/-- The map on singular `0`-chains sending a `0`-simplex to the chosen path joining the basepoint
to it. -/
def connChain : (CsingSSet (Sng X)).X 0 ⟶ (CsingSSet (Sng X)).X 1 :=
  ccDesc fun v => edge (conn w (pt0 v))

@[simp]
theorem connChain_gen (v : Sng X _⦋0⦌) : connChain w (gen v) = edge (conn w (pt0 v)) := by
  exact ccDesc_gen _ _

theorem d_connChain_gen (v : Sng X _⦋0⦌) :
    (CsingSSet (Sng X)).d 1 0 (connChain w (gen v)) = gen v - gen (constSimplex 0 w) := by
  rw [connChain_gen, d_edge, constSimplex_pt0]

/-- The correction operator `a ↦ a - ν(∂a)`, which lands in the cycles for every chain. -/
def corrHom : (CsingSSet (Sng X)).X 1 ⟶ (CsingSSet (Sng X)).X 1 :=
  𝟙 _ - (CsingSSet (Sng X)).d 1 0 ≫ connChain w

theorem corrHom_apply (a : (CsingSSet (Sng X)).X 1) :
    corrHom w a = a - connChain w ((CsingSSet (Sng X)).d 1 0 a) := rfl

theorem corrHom_eq_of_cycle (a : (CsingSSet (Sng X)).X 1)
    (ha : (CsingSSet (Sng X)).d 1 0 a = 0) : corrHom w a = a := by
  rw [corrHom_apply, ha, map_zero, sub_zero]

theorem d_corrHom : corrHom w ≫ (CsingSSet (Sng X)).d 1 0 = 0 := by
  refine chainComplexX_hom_ext fun s => ?_
  rw [ConcreteCategory.comp_apply]
  change (CsingSSet (Sng X)).d 1 0 (corrHom w (gen s)) = 0
  rw [corrHom_apply, d_gen_one]
  simp only [map_sub, d_gen_one, d_connChain_gen]
  abel

theorem d_corrHom_apply (a : (CsingSSet (Sng X)).X 1) :
    (CsingSSet (Sng X)).d 1 0 (corrHom w a) = 0 := by
  rw [← ConcreteCategory.comp_apply, d_corrHom]; rfl

theorem corrHom_gen (s : Sng X _⦋1⦌) :
    corrHom w (gen s) =
      gen s - edge (conn w (arc s 1)) + edge (conn w (arc s 0)) := by
  rw [corrHom_apply, d_gen_one, map_sub, connChain_gen, connChain_gen, face_zero_eq, face_one_eq,
    pt0_constSimplex, pt0_constSimplex]
  abel

theorem edge_connLoop_sub_corrHom_mem (s : Sng X _⦋1⦌) :
    edge (connLoop w (spath s)) - corrHom w (gen s) ∈ bdyOne X := by
  have h1 := edge_trans_sub_mem ((conn w (arc s 0)).trans (spath s)) (conn w (arc s 1)).symm
  have h2 := edge_trans_sub_mem (conn w (arc s 0)) (spath s)
  have h3 := edge_symm_add_mem (conn w (arc s 1))
  have hkey : edge (connLoop w (spath s)) - corrHom w (gen s) =
      (edge (((conn w (arc s 0)).trans (spath s)).trans (conn w (arc s 1)).symm) -
          (edge ((conn w (arc s 0)).trans (spath s)) + edge (conn w (arc s 1)).symm)) +
        (edge ((conn w (arc s 0)).trans (spath s)) -
          (edge (conn w (arc s 0)) + edge (spath s))) +
        (edge (conn w (arc s 1)).symm + edge (conn w (arc s 1))) := by
    rw [corrHom_gen, connLoop, ← edge_spath s]
    abel
  rw [hkey]
  exact add_mem (add_mem h1 h2) h3

/-- Correcting endpoints using the selected paths yields a rational cycle. -/
def correctedCycle : (CsingSSet (Sng X)).X 1 →ₗ[ℚ] oneCycles X :=
  (corrHom w).hom.codRestrict _ fun a ↦ (mem_oneCycles_iff (corrHom w a)).mpr
    (d_corrHom_apply w a)

/-- Every rational singular homology class lies in the span of the classes of
loops at the given point. -/
theorem range_span_eq_top :
    Submodule.span ℚ (Set.range (fun g => (hurewiczMonoidHom w g).toAdd)) = ⊤ := by
  let L := Submodule.span ℚ (Set.range (fun g => (hurewiczMonoidHom w g).toAdd))
  let project : (CsingSSet (Sng X)).X 1 ⟶ ModuleCat.of ℚ (H1 X ⧸ L) :=
    ModuleCat.ofHom (L.mkQ.comp ((oneClassMap X).comp (correctedCycle w)))
  have hproject : project = 0 := by
    refine chainComplexX_hom_ext fun s ↦ ?_
    change L.mkQ (h1mk (corrHom w (gen s)) (d_corrHom_apply w (gen s))) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have heq : loopH w (connLoop w (spath s)) =
        h1mk (corrHom w (gen s)) (d_corrHom_apply w (gen s)) :=
      h1mk_eq_of_sub_mem _ _ (edge_connLoop_sub_corrHom_mem w s)
    rw [← heq]
    exact Submodule.subset_span ⟨Path.Homotopic.Quotient.mk (connLoop w (spath s)), rfl⟩
  apply top_unique
  intro z _
  obtain ⟨a, ha, rfl⟩ := h1mk_surjective z
  have hzero := congrArg (fun f : (CsingSSet (Sng X)).X 1 ⟶ ModuleCat.of ℚ (H1 X ⧸ L) ↦ f a) hproject
  change L.mkQ (h1mk (corrHom w a) (d_corrHom_apply w a)) = 0 at hzero
  rw [h1mk_congr _ ha (corrHom_eq_of_cycle w a ha), Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hzero
  exact hzero

/-- The ordinary degree-one Hurewicz span in Mathlib's rational singular
homology functor on the actual topological space. -/
theorem rational_singular_h1_loop_span (T : Type) [TopologicalSpace T] [PathConnectedSpace T] (x : T) :
    ∃ h : FundamentalGroup T x →* Multiplicative
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj Q).obj (TopCat.of T)),
      Submodule.span ℚ (Set.range (fun g => (h g).toAdd)) = ⊤ := by
  exact ⟨hurewiczMonoidHom (X := TopCat.of T) x, range_span_eq_top (X := TopCat.of T) x⟩

end WP.V5.Stage1.CoreGenerator.SingularLoopSpan

#print axioms WP.V5.Stage1.CoreGenerator.SingularLoopSpan.rational_singular_h1_loop_span
