import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.GlobalMinimum

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open CutNeighborhood
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) {k : ℕ} (z : Fin k → ℍ)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- Global shortest separation excludes EVERY selected lift chamber from
all internal parameters, including returns to the starting chamber. -/
lemma shortest_line_avoids_all_selected
    (C D : selectedComponents Δ F z) (hCD : C≠D)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (_hℓ : 0<ℓ)
    (hC : a 0∈componentClosure Δ F C.val) (hD : a ℓ∈componentClosure Δ F D.val)
    (hmin : ∀ E H : selectedComponents Δ F z,E≠H →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F H.val,ℓ≤dist x y) :
    ∀ t∈Ioo 0 ℓ,∀ E : selectedComponents Δ F z,a t∉componentClosure Δ F E.val := by
  intro t ht E hE
  by_cases he : E=C
  · subst E
    have hm := hmin C D hCD (a t) hE (a ℓ) hD
    rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)] at hm
    linarith [ht.1]
  · have hm := hmin C E (Ne.symm he) (a 0) hC (a t) hE
    rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos ht.1] at hm
    exact (not_le_of_gt ht.2) hm

lemma endpoint_frontier_of_internal_avoidance (C : Set ℍ)
    (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0<ℓ)
    (hend : a ℓ∈C) (havoid : ∀ t∈Ioo 0 ℓ,a t∉C) : a ℓ∈frontier C := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hend,?_⟩
  have hcl : ℓ∈closure (Ioo 0 ℓ) := by
    rw [closure_Ioo (ne_of_lt hℓ)]
    exact ⟨hℓ.le,le_rfl⟩
  apply closure_mono (t:=Cᶜ) (fun x hx => ?_) (mem_closure_image ha.continuousAt hcl)
  obtain ⟨t,ht,rfl⟩ := hx
  exact havoid t ht

/-- The whole actual selected-lift family has a shortest genuine geodesic
frontier arc avoiding ALL its cores internally. Injectivity of its projected
interior and the two endpoint germs are deliberately separate next steps. -/
theorem exists_shortest_selected_frontier_arc
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hinj : ∀ i,InjOn (ambientMap Δ F (z i)) (coreImage Δ F (z i)))
    (hpair : Pairwise (fun i j => Disjoint
      (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j))))
    (C₀ D₀ : selectedComponents Δ F z) (hCD : C₀≠D₀)
    (x₀ y₀ : ℍ) (hx : x₀∈componentClosure Δ F C₀.val)
    (hy : y₀∈componentClosure Δ F D₀.val) (B : ℝ) (hB : dist x₀ y₀<B) :
    ∃ C D : selectedComponents Δ F z,C≠D ∧ ∃ a : ℝ → ℍ,∃ ℓ : ℝ,
      0<ℓ ∧ ℓ<B ∧ Isometry a ∧
      a 0∈frontier (componentClosure Δ F C.val) ∧ a ℓ∈frontier (componentClosure Δ F D.val) ∧
      (∀ t∈Ioo 0 ℓ,∀ E : selectedComponents Δ F z,a t∉componentClosure Δ F E.val) ∧
      ∀ E H : selectedComponents Δ F z,E≠H →
        ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F H.val,ℓ≤dist x y := by
  obtain ⟨C,D,hne,x,y,hxF,hyD,hpos,hlt,hmin⟩ :=
    exists_global_selected_pair_minimum Δ F z hinj hpair hs hd C₀ D₀ hCD x₀ y₀ hx hy B hB
  have hxy : x≠y := dist_pos.mp hpos
  obtain ⟨a,ha,h0,hend⟩ := exists_oriented_isometric_line x y hxy
  have hxC : a 0∈componentClosure Δ F C.val := by
    rw [h0]
    exact (componentClosure_closed Δ F C.val).frontier_subset hxF
  have hyC : a (dist x y)∈componentClosure Δ F D.val := by rw [hend];exact hyD
  have hav := shortest_line_avoids_all_selected Δ F z C D hne a ha (dist x y) hpos hxC hyC hmin
  exact ⟨C,D,hne,a,dist x y,hpos,hlt,ha,by simpa only [h0] using hxF,
    endpoint_frontier_of_internal_avoidance _ a ha.continuous _ hpos hyC (fun t ht => hav t ht D),
    hav,hmin⟩

end WP.V5.Stage1.FirstExteriorArc
