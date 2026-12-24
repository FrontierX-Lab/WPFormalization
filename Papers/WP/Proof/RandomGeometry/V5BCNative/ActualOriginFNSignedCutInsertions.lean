import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNTwistWordDerivative
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonTreeRetwist

/-! The signed first derivative of a physical cuff insertion, and the
finite ordered insertion list of every actual singleton-cut chamber walk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set hiding diagonal
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_add diagonal_val)

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem actual_origin_sl_variation_const (P : SL(2, ℝ)) :
    ActualOriginSLVariation (fun _ => P) (0 : M₂) := by
  intro i j
  exact hasDerivAt_const (0 : ℝ) (P i j)

private theorem actual_origin_diagonal_variation (s : ℝ) :
    ActualOriginSLVariation (fun t => diagonal (s*t)) (Matrix.diagonal ![s/2,-s/2]) := by
  have hx (r : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (r*t)) r 0 := by
    simpa only [mul_zero,Real.exp_zero,one_mul,mul_one,Function.comp_def] using
      (Real.hasDerivAt_exp (r*0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul r)
  intro i j
  fin_cases i <;> fin_cases j
  · convert hx (s/2) using 1
    · funext t
      change Real.exp (s*t/2) = Real.exp (s/2*t)
      congr 1
      ring
    · simp
  · simpa [diagonal_val] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [diagonal_val] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · convert hx (-s/2) using 1
    · funext t
      change (Real.exp (s*t/2))⁻¹ = Real.exp (-s/2*t)
      rw [←Real.exp_neg]
      congr 1
      ring
    · simp

/-- An actual shift in a signed axial frame has the conjugated diagonal
infinitesimal with exactly half the physical length parameter. -/
theorem actual_origin_conjugated_cuff_insertion_variation (P : SL(2, ℝ)) (s : ℝ) :
    ActualOriginSLVariation (fun t => P*diagonal (s*t)*P⁻¹)
      (P.val * Matrix.diagonal ![s/2,-s/2] * (P⁻¹).val) := by
  have h := actual_origin_sl_variation_mul _ _ _ _ (actual_origin_sl_variation_const P)
    (actual_origin_diagonal_variation s)
  have h' := actual_origin_sl_variation_mul _ _ _ _ h (actual_origin_sl_variation_const P⁻¹)
  simpa only [Matrix.zero_mul,zero_add,Matrix.mul_zero,add_zero] using h'

variable {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)

local notation "A" => (fun _ : Fin 1 => a)
local notation "T" => dualGraph R.val A
local notation "V" => Vertex R.val A
local notation "u" => (actualSingleCutComponentEquiv R.val a D.left)
local notation "v" => (actualSingleCutComponentEquiv R.val a D.right)

/-- Every edge of the actual singleton tree carries one genuine signed
axial translation on a physical lifted cuff, projected from SL. -/
theorem actual_origin_singleton_edge_signed_insertion
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho : Representation R) (Q : SL(2, ℝ)) (hNorm : NormalizesImageAxis rho a.deck Q)
    {x y : V} (hxy : (T).Adj x y) :
    ∃ (g : Deck R.val) (G : SL(2, ℝ)) (s : ℝ),
      project G = rho.hom g ∧
      ((s = 1 ∧ g • u = x ∧ g • v = y) ∨ (s = -1 ∧ g • u = y ∧ g • v = x)) ∧
      ∀ t, original_singleton_physical_weight a D rho Q t x y =
        project ((G*Q)*diagonal (s*t)*(G*Q)⁻¹) := by
  obtain ⟨_,_,_,hEdges,_,_,_⟩ := actual_single_cuff_tree_readout R.val a D hSimple
  rcases hEdges x y hxy with ⟨g,hx,hy⟩ | ⟨g,hy,hx⟩
  · obtain ⟨G,hG⟩ := QuotientGroup.mk_surjective (rho.hom g)
    refine ⟨g,G,1,hG,Or.inl ⟨rfl,hx,hy⟩,fun t => ?_⟩
    obtain ⟨_,_,hCov,hBase⟩ :=
      original_singleton_physical_weight_properties a D hSimple rho Q hNorm t
    rw [←hx,←hy,hCov,hBase,physicalAxisTranslation,←hG,one_mul]
    change project G * project (Q*diagonal t*Q⁻¹) * (project G)⁻¹ = _
    simp only [←project.map_inv,←project.map_mul]
    apply congrArg project
    group
  · obtain ⟨G,hG⟩ := QuotientGroup.mk_surjective (rho.hom g)
    refine ⟨g,G,-1,hG,Or.inr ⟨rfl,hy,hx⟩,fun t => ?_⟩
    obtain ⟨_,hRev,hCov,hBase⟩ :=
      original_singleton_physical_weight_properties a D hSimple rho Q hNorm t
    have hInv : diagonal (-t) = (diagonal t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←diagonal_add,neg_add_cancel]
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal_val]
    rw [hRev y x,←hy,←hx,hCov,hBase,physicalAxisTranslation,←hG,neg_one_mul,hInv]
    change (project G * project (Q*diagonal t*Q⁻¹) * (project G)⁻¹)⁻¹ = _
    simp only [←project.map_inv,←project.map_mul]
    apply congrArg project
    group

private theorem actual_origin_diagonal_zero : diagonal 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal_val]

/-- A signed SL insertion records its literal oriented physical wall,
with the original marked image of the translating deck representative. -/
def ActualOriginFNCutDartMatches (rho : Representation R) (Q : SL(2, ℝ))
    (b : (T).Dart) (s : SL(2, ℝ) × ℝ) : Prop :=
  ∃ (g : Deck R.val) (G : SL(2, ℝ)), project G = rho.hom g ∧ s.1 = G*Q ∧
    ((s.2 = 1 ∧ g • u = b.fst ∧ g • v = b.snd) ∨
      (s.2 = -1 ∧ g • u = b.snd ∧ g • v = b.fst))

/-- The actual directed chamber walk is transported by an ordered finite
product of signed physical SL axial shifts. Its derivative adds every
lift's genuine generator in the original marking frame. -/
theorem actual_origin_singleton_walk_signed_variation
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho : Representation R) (Q : SL(2, ℝ)) (hNorm : NormalizesImageAxis rho a.deck Q)
    {x y : V} (p : (T).Walk x y) :
    ∃ L : List (SL(2, ℝ) × ℝ), L.length = p.length ∧
      List.Forall₂ (ActualOriginFNCutDartMatches a D rho Q) p.darts L ∧
      (∀ t, treeWalkProduct (original_singleton_physical_weight a D rho Q t) p =
        project ((L.map fun (e : SL(2, ℝ) × ℝ) => e.1*diagonal (e.2*t)*e.1⁻¹).prod)) ∧
      (∀ e ∈ L, e.2 = 1 ∨ e.2 = -1) ∧
      ActualOriginSLVariation (fun t => (L.map fun (e : SL(2, ℝ) × ℝ) => e.1*diagonal (e.2*t)*e.1⁻¹).prod)
        ((L.map fun (e : SL(2, ℝ) × ℝ) => e.1.val * Matrix.diagonal ![e.2/2,-e.2/2] * (e.1⁻¹).val).sum) := by
  have hCore : ∃ L : List (SL(2, ℝ) × ℝ), L.length = p.length ∧
      List.Forall₂ (ActualOriginFNCutDartMatches a D rho Q) p.darts L ∧
      (∀ t, treeWalkProduct (original_singleton_physical_weight a D rho Q t) p =
        project ((L.map fun (e : SL(2, ℝ) × ℝ) => e.1*diagonal (e.2*t)*e.1⁻¹).prod)) ∧
      (∀ e ∈ L, e.2 = 1 ∨ e.2 = -1) := by
    induction p with
    | nil => exact ⟨[],rfl,List.Forall₂.nil,fun _ => (map_one project).symm,by simp⟩
    | cons hxy p ih =>
      obtain ⟨g,G,s,hG,hSign,hEdge⟩ :=
        actual_origin_singleton_edge_signed_insertion a D hSimple rho Q hNorm hxy
      obtain ⟨L,hLen,hDarts,hProd,hSgn⟩ := ih
      refine ⟨(G*Q,s)::L,?_,?_,fun t => ?_,?_⟩
      · simpa only [List.length_cons,SimpleGraph.Walk.length_cons] using congrArg (· + 1) hLen
      · exact List.Forall₂.cons ⟨g,G,hG,rfl,hSign⟩ hDarts
      · rw [treeWalkProduct_cons,hEdge,hProd,List.map_cons,List.prod_cons]
        exact (project.map_mul _ _).symm
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hSign.imp And.left And.left
        · exact hSgn e he
  obtain ⟨L,hLen,hDarts,hPath,hSgn⟩ := hCore
  refine ⟨L,hLen,hDarts,hPath,hSgn,?_⟩
  let W := L.map fun (e : SL(2, ℝ) × ℝ) => ((fun t => e.1*diagonal (e.2*t)*e.1⁻¹),
    e.1.val * Matrix.diagonal ![e.2/2,-e.2/2] * (e.1⁻¹).val)
  have hW : ∀ q ∈ W, q.1 0 = 1 ∧ ActualOriginSLVariation q.1 q.2 := by
    intro q hq
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    refine ⟨?_,actual_origin_conjugated_cuff_insertion_variation e.1 e.2⟩
    change e.1 * diagonal (e.2 * 0) * e.1⁻¹ = 1
    rw [mul_zero,actual_origin_diagonal_zero,mul_one,mul_inv_cancel]
  simpa only [W,List.map_map,Function.comp_def] using (actual_origin_sl_variation_prod_add W hW).2

end WP.V5.Brownian.BC
