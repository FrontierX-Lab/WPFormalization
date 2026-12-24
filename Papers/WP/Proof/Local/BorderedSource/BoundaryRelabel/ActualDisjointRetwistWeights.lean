import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineTreeRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineRetwistWallOrbit
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoincidentPhysicalSlide

/-! An original second physical twist reads the first deformation's
actual placement on each of its own disjoint lifted walls. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.RootedHolonomy.PositiveFrame (project)

variable {R : CofiniteSurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis R.val) (i j : Fin m)
  (D : CutSides (A i)) (E : CutSides (A j))

local notation "T" => (dualGraph R.val A)
local notation "V" => (Vertex R.val A)
local notation "C[" k "]" => (original_singleton_cut_collapse R.val A k)

/-- Original weights supported on distinct labelled cuffs have disjoint
support on every true original upstairs edge. -/
theorem original_fine_disjoint_retwist_weights (hA : IsSimpleCut R.val A) (hij : i ≠ j)
    (rho : Representation R) (P Q : SL(2,ℝ))
    (hP : NormalizesImageAxis rho (A i).deck P) (hQ : NormalizesImageAxis rho (A j).deck Q)
    (s t : ℝ) (x y : V) (hxy : (T).Adj x y) :
    original_fine_retwist_weight A i D rho P s x y = 1 ∨
      original_fine_retwist_weight A j E rho Q t x y = 1 := by
  obtain ⟨hne,L,hX,hY⟩ := hxy
  obtain ⟨k,d,hL⟩ := L.property
  by_cases hki : k = i
  · exact Or.inr (original_fine_retwist_weight_of_collapsed A j E hA rho Q hQ t
      ((original_singleton_cut_collapse_shared_wall R.val A j hA hne L hX hY k d hL).1
        (fun hkj => hij (hki.symm.trans hkj))))
  · exact Or.inl (original_fine_retwist_weight_of_collapsed A i D hA rho P hP s
      ((original_singleton_cut_collapse_shared_wall R.val A i hA hne L hX hY k d hL).1 hki))

/-- For every original edge of the second cuff, its new physical weight
is conjugated by the same first path placement on either of its shores. -/
theorem original_fine_retwist_next_weights (hA : IsSimpleCut R.val A) (hij : i ≠ j)
    (rho : Representation R) (P Q : SL(2,ℝ))
    (hP : NormalizesImageAxis rho (A i).deck P) (hQ : NormalizesImageAxis rho (A j).deck Q)
    (s t : ℝ) (o : V) :
    let F := original_fine_retwist_weight A i D rho P s
    let q := treePathProduct (native_dualGraph_isTree R.val A hA) F o
    let g := original_fine_retwist_weight A j E rho Q t
    let sigma : Representation R := ⟨original_fine_retwist_deck A i D hA rho P hP s o⟩
    ∃ Q' : SL(2,ℝ), NormalizesImageAxis sigma (A j).deck Q' ∧
      ∀ x y, (T).Adj x y → original_fine_retwist_weight A j E sigma Q' t x y = q x*g x y*(q x)⁻¹ := by
  intro F q g sigma
  let hT := native_dualGraph_isTree R.val A hA
  obtain ⟨a,b,hne,h₀,h₁,ha,hb,hFix,_⟩ := actual_fine_retained_wall_has_based_shores R.val A j E hA
  let Adj : (T).Adj a b := ⟨hne,originalLiftedWall R.val A j 1,h₀,h₁⟩
  have hC : C[i] a = C[i] b :=
    (original_singleton_cut_collapse_shared_wall R.val A i hA hne
      (originalLiftedWall R.val A j 1) h₀ h₁ j 1 rfl).1 hij.symm
  have hF : F a b = 1 := original_fine_retwist_weight_of_collapsed A i D hA rho P hP s hC
  obtain ⟨hFInv,_,_⟩ := original_fine_retwist_weight_properties A i D hA rho P hP s
  have hPlacements : q a = q b := by
    change treePathProduct hT F o a = treePathProduct hT F o b
    rw [treePathProduct_trans hT F (fun x y _ => hFInv x y) o a b,
      treePathProduct_adj hT F (fun x y _ => hFInv x y) Adj,hF,mul_one]
  have hSigma (d : Deck R.val) (x : V) : sigma.hom d*q x = q (d • x)*rho.hom d :=
    original_fine_retwist_deck_vertex_transport A i D hA rho P hP s o x d
  have hPrim : sigma.hom (A j).deck = q a*rho.hom (A j).deck*(q a)⁻¹ := by
    have h := hSigma (A j).deck a
    rw [hFix] at h
    exact eq_mul_inv_of_mul_eq h
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (q a)
  have hProject : project B = q a := hB
  let Q' := B*Q
  have hQ' : NormalizesImageAxis sigma (A j).deck Q' := by
    unfold NormalizesImageAxis
    rw [hPrim,physicalLength_conjugate]
    refine ⟨hQ.1,?_⟩
    rw [physical_slide_conjugate_frame Q B,hProject]
    exact congrArg (fun x : PSL2 => q a*x*(q a)⁻¹) hQ.2
  let g' := original_fine_retwist_weight A j E sigma Q' t
  obtain ⟨hInv,hCov,hValue⟩ := original_fine_retwist_weight_properties A j E hA rho Q hQ t
  obtain ⟨hInv',hCov',hValue'⟩ := original_fine_retwist_weight_properties A j E hA sigma Q' hQ' t
  change ∀ x y, g y x = (g x y)⁻¹ at hInv
  change ∀ x y, g' y x = (g' x y)⁻¹ at hInv'
  change ∀ d x y, g (d • x) (d • y) = rho.hom d*g x y*(rho.hom d)⁻¹ at hCov
  change ∀ d x y, g' (d • x) (d • y) = sigma.hom d*g' x y*(sigma.hom d)⁻¹ at hCov'
  have hAtAB : g' a b = q a*g a b*(q a)⁻¹ := by
    have hg : g a b = physicalAxisTranslation Q t := hValue a b ha hb
    have hg' : g' a b = physicalAxisTranslation Q' t := hValue' a b ha hb
    rw [hg,hg',physical_slide_conjugate_frame Q B,hProject]
  have hAtBA : g' b a = q b*g b a*(q b)⁻¹ := by
    rw [hInv a b,hInv' a b,hAtAB,hPlacements]
    group
  have hMove {x y : V} (h : g' x y = q x*g x y*(q x)⁻¹) (d : Deck R.val) :
      g' (d • x) (d • y) = q (d • x)*g (d • x) (d • y)*(q (d • x))⁻¹ := by
    rw [hCov d x y,hCov' d x y,h]
    calc
      _ = (sigma.hom d*q x)*g x y*(sigma.hom d*q x)⁻¹ := by group
      _ = _ := by rw [hSigma]; group
  refine ⟨Q',hQ',fun x y hxy => ?_⟩
  change g' x y = q x*g x y*(q x)⁻¹
  by_cases h : C[j] x = C[j] y
  · have he : g x y = 1 := original_fine_retwist_weight_of_collapsed A j E hA rho Q hQ t h
    have he' : g' x y = 1 := original_fine_retwist_weight_of_collapsed A j E hA sigma Q' hQ' t h
    simp only [he,he',mul_one,mul_inv_cancel]
  · obtain ⟨d,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ :=
      actual_fine_retained_wall_incidence_orbit R.val A j hA hne h₀ h₁ hxy h
    · exact hMove hAtAB d
    · exact hMove hAtBA d

#print axioms original_fine_disjoint_retwist_weights
#print axioms original_fine_retwist_next_weights

end WP.V5.BoundaryRelabelProposal
