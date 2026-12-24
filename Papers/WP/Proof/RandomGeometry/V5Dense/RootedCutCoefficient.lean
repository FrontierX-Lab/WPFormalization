import Papers.WP.Proof.RandomGeometry.V5Dense.ActualRootedCodeImage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.DenseAllrCutCoefficient
open WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut WP.V5.DenseAllrCutCode Finset
open scoped ENNReal
variable {n r g : ℕ} (D : MulticurveCutData n r)

/-- A root fixed by genus and every individually labelled edge force every
vertex and every edge orientation to be fixed on the connected actual cut. -/
theorem rooted_flip_eq_false (hc : D.ConnectedWithin Finset.univ)
    (hcuts : ∀e,∃U,D.IsSide e U) (root : Fin D.components)
    (hg : 1≤ g) (hroot : D.genus root=g) (hz : ∀c,c≠root → D.genus c=0)
    (b : Fin r→ Bool) (hb : D.FlipPreserves b) : b=(fun _=>false) := by
  obtain ⟨v,hgen,hcusp,hedge⟩ := hb
  have hvroot : v root=root := by
    by_contra h
    have hzero := hz (v root) h
    have h := hgen root
    rw [hzero,hroot] at h
    omega
  have hstep {a c : Fin D.components} (h : D.AdjacentWithin Finset.univ a c)
      (ha : v a=a) : v c=c := by
    obtain ⟨_,_,e,⟨h0,h1⟩|⟨h1,h0⟩⟩ := h
    · have he0 := hedge e 0
      have he1 := hedge e 1
      cases hbe : b e
      · simpa [hbe,h0,h1] using he1
      · have hac : a=c := by simpa [hbe,h0,h1,ha] using he0
        exact (endpoints_ne D hcuts e (h0.trans (hac.trans h1.symm))).elim
    · have he0 := hedge e 0
      have he1 := hedge e 1
      cases hbe : b e
      · simpa [hbe,h0,h1] using he0
      · have hac : a=c := by simpa [hbe,h0,h1,ha] using he1
        exact (endpoints_ne D hcuts e (h0.trans (hac.symm.trans h1.symm))).elim
  have hv (c : Fin D.components) : v c=c := by
    have hp := hc.2 root (Finset.mem_univ _) c (Finset.mem_univ _)
    induction hp with
    | refl => exact hvroot
    | tail hp hadj ih => exact hstep hadj ih
  funext e
  have he0 := hedge e 0
  cases hbe : b e
  · rfl
  · have he : D.edgeVertex (e,0)=D.edgeVertex (e,1) := by simpa [hbe,hv] using he0
    exact (endpoints_ne D hcuts e he).elim

theorem rooted_orientation_index_one (hc : D.ConnectedWithin Finset.univ)
    (hcuts : ∀e,∃U,D.IsSide e U) (root : Fin D.components)
    (hg : 1≤ g) (hroot : D.genus root=g) (hz : ∀c,c≠root → D.genus c=0) :
    D.orientationStabilizerIndex=1 := by
  classical
  unfold MulticurveCutData.orientationStabilizerIndex
  have hd : D.FlipPreserves (fun _=>false) := by refine ⟨Equiv.refl _,?_,?_,?_⟩ <;>simp
  letI : Unique {b : Fin r→ Bool //D.FlipPreserves b} :=
    ⟨⟨fun _=>false,hd⟩,fun b=>Subtype.ext (rooted_flip_eq_false D hc hcuts root hg hroot hz b.val b.property)⟩
  exact Nat.card_unique

/-- For a unique genus-g root with g>=2, neither side of any separating edge
can be an unlabelled one-handle side. This proves the actual symmetry factor. -/
theorem rooted_oneHandleCount_zero (hc : D.ConnectedWithin Finset.univ)
    (hcuts : ∀e,∃U,D.IsSide e U) (root : Fin D.components)
    (hg : 2≤ g) (hroot : D.genus root=g) (hz : ∀c,c≠root → D.genus c=0) :
    D.oneHandleCount=0 := by
  classical
  have hnone : ∀e : Fin r,¬D.HasOneHandleSide e := by
    intro e he
    obtain ⟨U,hside,hgen,_⟩ := he
    have hcard := internal_card_add_one D hc hcuts U hside.2.2.2.1
    have hsum : (∑c∈U,D.genus c)=1 := by
      unfold MulticurveCutData.SideGenus at hgen
      omega
    by_cases hr : root∈U
    · have hsingle : (∑c∈U,D.genus c)=g := by
        rw [Finset.sum_eq_single root]
        · exact hroot
        · intro c _ hne;exact hz c hne
        · intro hn;exact (hn hr).elim
      omega
    · have hzero : (∑c∈U,D.genus c)=0 := by
        apply Finset.sum_eq_zero
        intro c hc
        apply hz c
        intro h;subst c;exact hr hc
      omega
  simp [MulticurveCutData.oneHandleCount,hnone]

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {k : Fin r→ ℕ}

/-- Exact original ordered multicurve coefficient for EVERY actual all-r
planar tree, including all nonstars. The source coefficient is not assumed one. -/
theorem actual_planar_coefficient_one (hg : 2≤ g) (o : GeneralPlanarOrbit T g n r k) :
    T.coefficient o.val=1 := by
  have h1 : 1≤ g := by omega
  have hcuts : ∀e,∃U,(T.cut o.val).IsSide e U := fun e=>
    ⟨(actual_planar_sides T o e).choose,(actual_planar_sides T o e).choose_spec.1⟩
  have hs := actualGenusRoot_spec T h1 o
  have hor := rooted_orientation_index_one (T.cut o.val) (T.cut_connected o.val) hcuts
    (actualGenusRoot T h1 o) h1 hs.1 hs.2
  have hhandle := rooted_oneHandleCount_zero (T.cut o.val) (T.cut_connected o.val) hcuts
    (actualGenusRoot T h1 o) hg hs.1 hs.2
  simp only [MulticurveTopology.coefficient,hhandle,hor,pow_zero,Nat.cast_one,mul_one,inv_one]

#print axioms rooted_flip_eq_false
#print axioms rooted_orientation_index_one
#print axioms rooted_oneHandleCount_zero
#print axioms actual_planar_coefficient_one
end WP.V5.DenseAllrCutCoefficient
