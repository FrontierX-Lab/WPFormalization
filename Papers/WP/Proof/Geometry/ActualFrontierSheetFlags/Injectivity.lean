import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.Assignment

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.Geometry.HyperbolicModel WP.V5.Stage1.PhysicalSides

theorem section_projection_injective
    (Γ:Subgroup SL(2,ℝ)) {X:Type u} [TopologicalSpace X]
    (J:C(X,OrbitSurface Γ)) (hJ:Function.Injective J) (A:Set X)
    (L:C(A,ℍ)) (hp:∀p,OrbitSurface.projection Γ (L p)=J p.val) :
    Set.InjOn (OrbitSurface.projection Γ) (range L):=by
  rintro x ⟨p,rfl⟩ y ⟨q,rfl⟩ he
  exact congrArg L (Subtype.ext (hJ ((hp p).symm.trans (he.trans (hp q)))))

/-- Two actual sheets occupying the SAME original physical side are
identical. Component uniqueness first fixes the face. The actual section
then fixes a point inside that side, and freeness fixes the deck mover
and its original finite frontier point. -/
theorem same_physical_flag_sheet_eq
    (Γ:Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ]
    {X:Type u} [TopologicalSpace X] {I:Type v}
    (J:C(X,OrbitSurface Γ)) (hJ:Function.Injective J) (G:Set X)
    (k:I → ConnectedComponents {p:X //p∉G}) (hk:Function.Injective k)
    (L:∀i:I,C(componentRegion G (k i),ℍ))
    (hL:∀i p,OrbitSurface.projection Γ (L i p)=J p.val)
    (H:(ℝ×ℝ)≃ₜℍ) (t r:ℝ) (hr:0<r)
    (labels:Bool → ConnectedComponents {p:X //p∉G}) (b:Bool)
    (i j:I) (x y:ℍ) (gamma delta:Γ)
    (hx:gamma • H (t,0)=x) (hy:delta • H (t,0)=y)
    (hi:k i=labels b) (hj:k j=labels b)
    (hri:∀v∈sideBox t r b,gamma • H v∈range (L i))
    (hrj:∀v∈sideBox t r b,delta • H v∈range (L j)) :i=j ∧ x=y:=by
  have hij:i=j:=hk (hi.trans hj.symm)
  subst j
  let v:=sideProbe t r b
  have hv:v∈sideBox t r b:=sideProbe_mem t r hr b
  have he:gamma • H v=delta • H v:=
    section_projection_injective Γ J hJ _ (L i) (hL i) (hri v hv) (hrj v hv)
      ((OrbitSurface.projection_smul Γ gamma _).trans (OrbitSurface.projection_smul Γ delta _).symm)
  have hgd:gamma=delta:=IsCancelSMul.right_cancel gamma delta (H v) he
  exact ⟨rfl,hx.symm.trans ((congrArg (fun g:Γ=>g • H (t,0)) hgd).trans hy)⟩

/-- Literal three-preimages formulation of cardinality at most TWO.
The face index and frontier-point multiplicities are both retained. -/
theorem physical_frontier_three_preimages
    (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X:Type u} [TopologicalSpace X] {I:Type v}
    (J:C(X,OrbitSurface Γ)) (hJ:Function.Injective J) (G:Set X)
    (k:I → ConnectedComponents {p:X //p∉G}) (hk:Function.Injective k)
    (L:∀i:I,C(componentRegion G (k i),ℍ))
    (hL:∀i p,OrbitSurface.projection Γ (L i p)=J p.val)
    (F:ℝ×ℝ → X) (H:(ℝ×ℝ)≃ₜℍ) (t r:ℝ) (hr:0<r)
    (hF:ContinuousOn F (fullBox t r))
    (hp:∀v∈fullBox t r,OrbitSurface.projection Γ (H v)=J (F v))
    (hzero:∀v∈fullBox t r,F v∈G ↔ v.2=0)
    (labels:Bool → ConnectedComponents {p:X //p∉G})
    (hlabels:∀b:Bool,∀v∈sideBox t r b,∃h:F v∉G,
      ConnectedComponents.mk (⟨F v,h⟩:{p:X //p∉G})=labels b)
    (i0 i1 i2:I) (x0 x1 x2:ℍ)
    (hx0:x0∈frontier (range (L i0))) (hx1:x1∈frontier (range (L i1)))
    (hx2:x2∈frontier (range (L i2)))
    (hp0:OrbitSurface.projection Γ x0=J (F (t,0)))
    (hp1:OrbitSurface.projection Γ x1=J (F (t,0)))
    (hp2:OrbitSurface.projection Γ x2=J (F (t,0))) :
    (i0=i1 ∧ x0=x1) ∨ (i0=i2 ∧ x0=x2) ∨ (i1=i2 ∧ x1=x2):=by
  obtain ⟨b0,g0,hg0,hk0,hr0⟩:=frontier_occupies_physical_flag Γ J hJ G F H t r hr hF hp hzero labels hlabels
    (k i0) (L i0) (hL i0) x0 hx0 hp0
  obtain ⟨b1,g1,hg1,hk1,hr1⟩:=frontier_occupies_physical_flag Γ J hJ G F H t r hr hF hp hzero labels hlabels
    (k i1) (L i1) (hL i1) x1 hx1 hp1
  obtain ⟨b2,g2,hg2,hk2,hr2⟩:=frontier_occupies_physical_flag Γ J hJ G F H t r hr hF hp hzero labels hlabels
    (k i2) (L i2) (hL i2) x2 hx2 hp2
  have hb:b0=b1 ∨ b0=b2 ∨ b1=b2:=by cases b0 <;> cases b1 <;> cases b2 <;> simp
  rcases hb with hb|hb|hb
  · subst b1
    exact Or.inl (same_physical_flag_sheet_eq Γ J hJ G k hk L hL H t r hr labels b0
      i0 i1 x0 x1 g0 g1 hg0 hg1 hk0 hk1 hr0 hr1)
  · subst b2
    exact Or.inr (Or.inl (same_physical_flag_sheet_eq Γ J hJ G k hk L hL H t r hr labels b0
      i0 i2 x0 x2 g0 g2 hg0 hg2 hk0 hk2 hr0 hr2))
  · subst b2
    exact Or.inr (Or.inr (same_physical_flag_sheet_eq Γ J hJ G k hk L hL H t r hr labels b1
      i1 i2 x1 x2 g1 g2 hg1 hg2 hk1 hk2 hr1 hr2))

/-- Set-theoretic cardinality form of the literal no-three-preimages
condition; no finiteness premise is added. -/
theorem encard_le_two_of_no_three {X:Type u} (S:Set X)
    (h:∀a∈S,∀b∈S,∀c∈S,a=b ∨ a=c ∨ b=c):S.encard≤2:=by
  classical
  by_cases hs:S.Subsingleton
  · exact (Set.encard_le_one_iff_subsingleton.mpr hs).trans (by norm_num)
  · unfold Set.Subsingleton at hs
    push Not at hs
    obtain ⟨a,ha,b,hb,hab⟩:=hs
    have hsub:S⊆{a,b}:=by
      intro c hc
      rcases h a ha b hb c hc with he|he|he
      · exact False.elim (hab he)
      · exact Or.inl he.symm
      · exact Or.inr he.symm
    exact (Set.encard_mono hsub).trans_eq (Set.encard_pair hab)

end WP.V5.Stage1.SheetFlags
