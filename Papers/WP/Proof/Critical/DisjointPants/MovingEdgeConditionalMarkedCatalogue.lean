import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConditionalFixedEnds
import Papers.WP.Proof.Critical.CutCanonicalPartition

/-! The prescribed old labels on an actual planar leaf are retained in
the finite shape sum for the K.11 conditional simplex integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Critical.DisjointPants

open Set Finset Filter WP WP.External WP.Critical WP.Critical.CutGraphOrbits
open WP.V5.Stage1.TrueCutExpectation
open scoped ENNReal BigOperators Classical _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The same prescribed labels occur at the planar degree-one vertex
on the actual complement cut graph. -/
def cutOrbitHasFixedOldLeaf {g N k j : ℕ} (q : T.Orbit g N k)
    (e : Fin j ↪ Fin N) : Prop :=
  ∃ a : Fin (T.cut q).components,
    (T.cut q).genus a = 0 ∧ CutGraphData.degree (T.cut q) a = 1 ∧
    ∀ i, (T.cut q).cuspVertex (e i) = a

private abbrev ShapeVertexCount (k : ℕ) := {Q : Fin (2*k+1) // 1 ≤ Q.val}

private abbrev ShapeSizes (Q : ℕ) := Fin (Q+1) × (Fin (Q+1) × Fin (Q+1))

private def vertexPartitionOf {Q : ℕ} {s : ShapeSizes Q}
    (p : Fin Q ≃ (Fin s.1.val ⊕ (Fin s.2.1.val ⊕ Fin s.2.2.val))) :
    CutVertexPartition Q s.1.val s.2.1.val s.2.2.val := ⟨p⟩

private abbrev MarkedLeafShape (k : ℕ) :=
  Σ Q : ShapeVertexCount k,
    Σ S : {S : CutSkeleton k Q.val.val // S.Connected},
      Σ s : ShapeSizes Q.val.val,
        {p : Fin Q.val.val ≃ (Fin s.1.val ⊕ (Fin s.2.1.val ⊕ Fin s.2.2.val)) //
          1 ≤ s.2.2.val ∧
          (∀ i, S.val.degree ((vertexPartitionOf p).oneVertex i) = 1) ∧
          (∀ i, S.val.degree ((vertexPartitionOf p).twoVertex i) = 2)} ×
          Fin s.1.val

private def shapeOrbits {g N k j : ℕ} (e : Fin j ↪ Fin N) (a : MarkedLeafShape k) :
    Finset (Orbits T a.2.1.val (g:=g) (n:=N)) := by
  classical
  let S := a.2.1.val
  let R := vertexPartitionOf a.2.2.2.1.val
  let i₀ := a.2.2.2.2
  letI : Finite (Orbits T S (g:=g) (n:=N)) :=
    Finite.of_injective (boundedAllocation T S) (boundedAllocation_injective T S)
  letI := Fintype.ofFinite (Orbits T S (g:=g) (n:=N))
  exact Finset.univ.filter fun o => PartitionAdmissible S R (boundedAllocation T S o) ∧
    ∀ i, (boundedAllocation T S o).2 (e i) = R.oneVertex i₀

private theorem in_shape_orbits {g N k j : ℕ} (hk : 1≤k) (hg : k+2≤g)
    (e : Fin j ↪ Fin N) (o : T.Orbit g N k) (ho : cutOrbitHasFixedOldLeaf T o e) :
    ∃ (a : MarkedLeafShape k) (p : Orbits T a.2.1.val (g:=g) (n:=N)),
      p ∈ shapeOrbits T e a ∧ p.val = o := by
  obtain ⟨x,hGen,hDegree,hLabels⟩ := ho
  let D := T.cut o
  have hc := T.cut_connected o
  have ht := CutGraphData.components_le_twice_edges D hk hc
  have hpos := CutGraphData.components_pos_of_connected D hc
  have hn := CutGraphData.canonicalPartition_counts_le D
  let Q : ShapeVertexCount k := ⟨⟨D.components,by omega⟩,hpos⟩
  let S : {S : CutSkeleton k Q.val.val // S.Connected} :=
    ⟨CutGraphData.actualSkeleton D,CutGraphData.actualSkeleton_connected D hc⟩
  let s : ShapeSizes Q.val.val := (⟨CutGraphData.oneCount D,by dsimp only [Q]; omega⟩,
    ⟨CutGraphData.twoCount D,by dsimp only [Q]; omega⟩,
    ⟨CutGraphData.baseStableCount D,by dsimp only [Q]; omega⟩)
  let p : Orbits T S.val (g:=g) (n:=N) := ⟨o,⟨CutGraphData.actualSkeletonRealization D⟩⟩
  let E := realization T S.val p
  let R₀ := CutGraphData.canonicalPartition D
  let R := R₀.transport E.vertices
  have hFit := CutGraphData.canonicalPartition_fits D hk hc
  have hW : 1 ≤ CutGraphData.baseStableCount D :=
    partition_requires_stable_vertex T S.val _ _ _ hg p ⟨R₀,hFit⟩
  have hn₁ (i : Fin s.1.val) : S.val.degree (R.oneVertex i) = 1 := by
    rw [CutVertexPartition.transport_oneVertex,←E.degree_eq]
    exact (hFit.1 i).2
  have hn₂ (i : Fin s.2.1.val) : S.val.degree (R.twoVertex i) = 2 := by
    rw [CutVertexPartition.transport_twoVertex,←E.degree_eq]
    exact (hFit.2.1 i).2
  let i₀ := Fintype.equivFin (CutGraphData.OneVertices D) ⟨x,hGen,hDegree⟩
  have hx : R₀.oneVertex i₀ = x := by
    change ((Fintype.equivFin (CutGraphData.OneVertices D)).symm i₀).val = x
    rw [Equiv.symm_apply_apply]
  let a : MarkedLeafShape k := ⟨Q,S,s,⟨R.vertices,hW,hn₁,hn₂⟩,i₀⟩
  refine ⟨a,p,?_,rfl⟩
  simp only [shapeOrbits,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨?_,?_⟩
  · change PartitionAdmissible S.val R (boundedAllocation T S.val p)
    refine ⟨?_,?_,?_⟩
    · intro i
      change D.genus (E.vertices.symm (E.vertices (R₀.oneVertex i))) = 0
      rw [Equiv.symm_apply_apply]
      exact (hFit.1 i).1
    · intro i
      change D.genus (E.vertices.symm (E.vertices (R₀.twoVertex i))) = 0
      rw [Equiv.symm_apply_apply]
      exact (hFit.2.1 i).1
    · intro i
      change Stable (D.genus (E.vertices.symm (E.vertices (R₀.stableVertex i))))
        (S.val.degree (E.vertices (R₀.stableVertex i)))
      rw [Equiv.symm_apply_apply,←E.degree_eq]
      exact hFit.2.2 i
  · intro i
    change E.vertices (D.cuspVertex (e i)) = R.oneVertex i₀
    rw [CutVertexPartition.transport_oneVertex,hx,hLabels i]

/-- Sum all actual one- or two-edge orbits at a prescribed marked old
leaf. The finitely many shapes do not change with the genus, cusp count,
labels or positive lengths. -/
theorem moving_edge_conditional_marked_catalogue_estimate
    (MI : MirzakhaniIntegration G H T) (k j r : ℕ) (hk : 1 ≤ k) (hk₂ : k ≤ 2)
    (hj : j = 1 ∨ j = 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      ((j+n:ℕ):ℝ) ≤ Real.sqrt g → ∀ (hr : r ≤ j+n) (e : Fin j ↪ Fin r)
      (s : Fin r → ℝ) (S B : ℝ), 0 ≤ S → 0 ≤ B → (∀ i, s i ∈ Icc 0 S) →
      (∑ o ∈ Finset.univ.filter (fun o : T.Orbit g (j+n) k =>
          cutOrbitHasFixedOldLeaf T o (e.trans (Fin.castLEEmb hr))),
        conditionalComplementOrbitIntegral T o hr s B) ≤
      ENNReal.ofReal (C*Real.exp (r*S/2+B)*(1+B)^4*(g:ℝ)^(-(j:ℝ)/2)) := by
  classical
  have hFor (a : MarkedLeafShape k) :=
    moving_edge_conditional_fixed_ends_estimate T MI hj hk hk₂ a.1.property a.2.2.2.1.property.1
      a.2.1.val a.2.1.property (vertexPartitionOf a.2.2.2.1.val)
      a.2.2.2.1.property.2.1 a.2.2.2.1.property.2.2 a.2.2.2.2 1 one_pos r
  choose C hC G₀ hFor using hFor
  let Ctot := (∑ a, C a)+1
  refine ⟨Ctot,add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun a _ => (hC a).le)) one_pos,
    max (k+2) (Finset.univ.sup G₀),?_⟩
  intro g hg n hN hr e s S B hS hB hs
  let E := e.trans (Fin.castLEEmb hr)
  let f (o : T.Orbit g (j+n) k) := conditionalComplementOrbitIntegral T o hr s B
  let F := Finset.univ.filter (fun o : T.Orbit g (j+n) k => cutOrbitHasFixedOldLeaf T o E)
  let O (a : MarkedLeafShape k) := shapeOrbits T (g:=g) E a
  let Y (a : MarkedLeafShape k) := (O a).image (fun o => o.val)
  have hSub : (F : Set (T.Orbit g (j+n) k)) ⊆ ⋃ a, (Y a : Set (T.Orbit g (j+n) k)) := by
    intro o ho
    have hx := (Finset.mem_filter.mp ho).2
    obtain ⟨a,p,hp,rfl⟩ := in_shape_orbits T hk ((le_max_left _ _).trans hg) E o hx
    exact mem_iUnion.mpr ⟨a,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
  have hWeighted : (∑ o ∈ F, f o) ≤ ∑ a : MarkedLeafShape k, ∑ o ∈ O a, f o.val := by
    calc
      _ = ∑' o : (F : Set (T.Orbit g (j+n) k)), f o.val := (Finset.tsum_subtype F f).symm
      _ ≤ ∑' o : ⋃ a, (Y a : Set (T.Orbit g (j+n) k)), f o.val := ENNReal.tsum_mono_subtype f hSub
      _ ≤ ∑ a : MarkedLeafShape k, ∑' o : (Y a : Set (T.Orbit g (j+n) k)), f o.val :=
        ENNReal.tsum_iUnion_le f _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = ∑ o ∈ Y a, f o := Finset.tsum_subtype (Y a) f
          _ = _ := Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g from (by omega : 1 ≤ k+2).trans
    ((le_max_left _ _).trans hg))
  let K := Real.exp (r*S/2+B)*(1+B)^4*(g:ℝ)^(-(j:ℝ)/2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBound (a : MarkedLeafShape k) : (∑ o ∈ O a, f o.val) ≤ ENNReal.ofReal (C a*K) := by
    have hG := (Finset.le_sup (f:=G₀) (Finset.mem_univ a)).trans ((le_max_right _ _).trans hg)
    have h := hFor a g hG n (by simpa only [one_mul] using hN) hr e s S B hS hB hs (O a)
      (fun o ho => by
        change o ∈ shapeOrbits T E a at ho
        unfold shapeOrbits at ho
        exact (Finset.mem_filter.mp ho).2)
    have hExp : 1-(a.2.2.1.2.2.val:ℝ)-((a.2.2.1.2.1.val:ℝ)+j)/2 ≤ -(j:ℝ)/2 := by
      have hw : (1:ℝ) ≤ (a.2.2.1.2.2.val:ℝ) := by exact_mod_cast a.2.2.2.1.property.1
      have hv : (0:ℝ) ≤ (a.2.2.1.2.1.val:ℝ) := Nat.cast_nonneg _
      linarith only [hw,hv]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show C a*K=C a*Real.exp (r*S/2+B)*(1+B)^4*(g:ℝ)^(-(j:ℝ)/2) by dsimp only [K]; ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hg₁ hExp)
      (mul_nonneg (mul_nonneg (hC a).le (Real.exp_pos _).le) (by positivity))
  calc
    (∑ o ∈ F, f o) ≤ ∑ a : MarkedLeafShape k, ENNReal.ofReal (C a*K) :=
      hWeighted.trans (Finset.sum_le_sum fun a _ => hBound a)
    _ ≤ ENNReal.ofReal (Ctot*K) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (hC a).le hK),←Finset.sum_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hK)
    _ = _ := by congr 1; dsimp only [K]; ring

private theorem exceptional_orbit_integrals_le_index {g N k r : ℕ}
    (C : ℝ) (hk : 1≤k) (hg : k+Nat.ceil C+3 ≤ g) (hr : r ≤ N)
    (s : Fin r → ℝ) (B : ℝ) :
    (∑ o ∈ Finset.univ.filter (fun o : T.Orbit g N k => Nonempty (NumericBadRoot (T.cut o) C)),
      conditionalComplementOrbitIntegral T o hr s B) ≤
    ∑ a : ComplexIndex T (g:=g) (n:=N) (r:=k),
      conditionalComplementOrbitIntegral T (complexOrbit T a) hr s B := by
  classical
  let U := Finset.univ.filter (fun o : T.Orbit g N k => Nonempty (NumericBadRoot (T.cut o) C))
  let f (o : T.Orbit g N k) := conditionalComplementOrbitIntegral T o hr s B
  have hIndex (o : (U : Set (T.Orbit g N k))) :
      ∃ a : ComplexIndex T (g:=g) (n:=N) (r:=k), complexOrbit T a = o.val :=
    exists_complex_index T C hk hg o.val (Classical.choice (Finset.mem_filter.mp o.property).2)
  let F (o : (U : Set (T.Orbit g N k))) := (hIndex o).choose
  have hF (o) : complexOrbit T (F o) = o.val := (hIndex o).choose_spec
  have hInj : Function.Injective F := fun o p h => Subtype.ext
    ((hF o).symm.trans ((congrArg (complexOrbit T) h).trans (hF p)))
  let J (a : ComplexIndex T (g:=g) (n:=N) (r:=k)) := f (complexOrbit T a)
  change (∑ o ∈ U, f o) ≤ ∑ a, J a
  calc
    _ = ∑' o : (U : Set (T.Orbit g N k)), f o.val := (Finset.tsum_subtype U f).symm
    _ = ∑' o : (U : Set (T.Orbit g N k)), J (F o) := tsum_congr (fun o => (congrArg f (hF o)).symm)
    _ ≤ ∑' a, J a := ENNReal.tsum_comp_le_tsum_of_injective hInj J
    _ = _ := tsum_fintype _

/-- The complete numerical K.11 witness envelope after the actual fixed
old labels have been inserted. The marked planar leaf and all exceptional
refinements are summed on the same catalogue of original complement cuts. -/
theorem moving_edge_conditional_numeric_bad_or_fixed_old_bound
    (MI : MirzakhaniIntegration G H T) (r k : ℕ) (hk : 1≤k) (hk₂ : k≤2)
    (K : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ → ℕ,
      (∀ᶠ g in atTop, ((1+n g : ℕ):ℝ) ≤ Real.sqrt g) →
      ∀ᶠ g in atTop, ∀ (hr : r ≤ 1+n g) (e : Fin 1 ↪ Fin r)
      (s : Fin r → ℝ) (S B : ℝ), 0≤S → 0≤B → (∀ i, s i ∈ Icc 0 S) →
      (∑ o ∈ Finset.univ.filter (fun o : T.Orbit g (1+n g) k =>
          Nonempty (NumericBadRoot (T.cut o) K) ∨ cutOrbitHasFixedOldLeaf T o (e.trans (Fin.castLEEmb hr))),
        conditionalComplementOrbitIntegral T o hr s B) ≤
      ENNReal.ofReal (C*Real.exp (r*S/2+B)*(1+B)^4*(g:ℝ)^(-1/2:ℝ)) := by
  classical
  obtain ⟨C₁,hC₁,hComplex⟩ := moving_edge_conditional_exceptional_graph_half_estimate_uniform T MI r 1 one_pos
  obtain ⟨C₂,hC₂,G₂,hLeaf⟩ := moving_edge_conditional_marked_catalogue_estimate T MI k 1 r hk hk₂ (Or.inl rfl)
  refine ⟨C₁+C₂,add_pos hC₁ hC₂,?_⟩
  intro n hn
  have hN : ∀ᶠ g in atTop, 1≤1+n g ∧ ((1+n g:ℕ):ℝ)≤1*Real.sqrt g :=
    hn.mono (fun g hg => ⟨by omega,by simpa only [one_mul] using hg⟩)
  filter_upwards [hComplex (fun g => 1+n g) hN,hn,eventually_ge_atTop (k+Nat.ceil K+3),
    eventually_ge_atTop G₂] with g hg hNg hG₁ hG₂
  intro hr e s S B hS hB hs
  let A := Real.exp (r*S/2+B)*(1+B)^4*(g:ℝ)^(-1/2:ℝ)
  let f (o : T.Orbit g (1+n g) k) := conditionalComplementOrbitIntegral T o hr s B
  let F₁ (o : T.Orbit g (1+n g) k) := Nonempty (NumericBadRoot (T.cut o) K)
  let F₂ (o : T.Orbit g (1+n g) k) := cutOrbitHasFixedOldLeaf T o (e.trans (Fin.castLEEmb hr))
  have hC := (exceptional_orbit_integrals_le_index T K hk hG₁ hr s B).trans (hg hk hk₂ hr s S B hS hB hs)
  have hL := hLeaf g hG₂ (n g) hNg hr e s S B hS hB hs
  have h₁ : (∑ o ∈ Finset.univ.filter F₁, f o) ≤ ENNReal.ofReal (C₁*A) := by
    convert hC using 2
    dsimp only [A]
    ring
  have h₂ : (∑ o ∈ Finset.univ.filter F₂, f o) ≤ ENNReal.ofReal (C₂*A) := by
    convert hL using 2
    dsimp only [A]
    push_cast
    ring
  have hSplit : (∑ o ∈ Finset.univ.filter (fun o => F₁ o ∨ F₂ o), f o) ≤
      (∑ o ∈ Finset.univ.filter F₁, f o)+(∑ o ∈ Finset.univ.filter F₂, f o) := by
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro o _
    by_cases h₁ : F₁ o <;> by_cases h₂ : F₂ o <;> simp [h₁,h₂]
  refine hSplit.trans ((add_le_add h₁ h₂).trans_eq ?_)
  have hA : 0≤A := by dsimp only [A]; positivity
  rw [←ENNReal.ofReal_add (mul_nonneg hC₁.le hA) (mul_nonneg hC₂.le hA),←add_mul]
  congr 1
  dsimp only [A]
  ring

end WP.V5.Critical.DisjointPants
