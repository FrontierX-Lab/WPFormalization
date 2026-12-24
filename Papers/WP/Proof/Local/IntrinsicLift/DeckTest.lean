import Papers.WP.Proof.Local.IntrinsicLift.Rigidity

/-! A local test for membership in the actual source deck group. The test uses
its original covering fibres and local isometric projection, not an added
lift-identification or injectivity assumption. -/
noncomputable section
set_option autoImplicit false
universe u
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking

theorem sourceDeck_invariant (S : QuotientSurface.{u}) (d : sourceDeck S)
    {z : ℍ} (hz : z∈S.domain) : (d:PSL2) • z∈S.domain :=
  S.invariant (sourceDeckHom S d) z hz

theorem sourceDeck_project (S : QuotientSurface.{u}) (d : sourceDeck S)
    {z : ℍ} (hz : z∈S.domain) : S.project ((d:PSL2) • z)=S.project z :=
  ((S.fibers z hz ((d:PSL2) • z) (sourceDeck_invariant S d hz)).mpr
    ⟨sourceDeckHom S d,rfl⟩).symm

/-- An actual plane isometry whose projected action is locally the identity
is an actual deck transformation. Completeness is only imposed on the ambient
surface, where its local projection balls are used. -/
theorem mem_sourceDeck_of_project_eq_on_open (S : QuotientSurface.{u})
    (hc : S.domain=univ) (g : PSL2) (U : Set ℍ) (hU : IsOpen U)
    (hn : U.Nonempty) (he : ∀z∈U,S.project (g • z)=S.project z) :
    g∈sourceDeck S := by
  have hzDomain (z : ℍ) : z∈S.domain := by rw [hc]; trivial
  obtain ⟨z0,hz0⟩:=hn
  obtain ⟨δ,hδ⟩:=(S.fibers z0 (hzDomain z0) (g • z0) (hzDomain _)).mp
    (he z0 hz0).symm
  let d : sourceDeck S := (sourceDeckEquiv S).symm δ
  have hd : (d:PSL2) • z0=g • z0 := by
    have haction:=sourceDeckEquiv_action S d z0
    rw [MulEquiv.apply_symm_apply] at haction
    exact haction.symm.trans hδ
  let q : PSL2 := (d:PSL2)⁻¹*g
  have hq0 : q • z0=z0 := by
    change ((d : PSL2)⁻¹ * g) • z0 = z0
    rw [mul_smul,←hd,inv_smul_smul]
  have hqProj (z : ℍ) (hz : z∈U) : S.project (q • z)=S.project z := by
    change S.project (((d : PSL2)⁻¹ * g) • z) = S.project z
    rw [mul_smul]
    exact (sourceDeck_project S d⁻¹ (hzDomain _)).trans (he z hz)
  have hzint : z0∈interior S.domain := by rw [hc,interior_univ]; trivial
  obtain ⟨r,hr,_,hrIso,_⟩:=S.local_area z0 hzint
  let V : Set ℍ := U∩Metric.ball z0 r∩(fun z:ℍ=>q • z) ⁻¹' Metric.ball z0 r
  have hV : IsOpen V :=
    (hU.inter Metric.isOpen_ball).inter
      (Metric.isOpen_ball.preimage (isometry_smul ℍ q).continuous)
  have hVn : V.Nonempty := ⟨z0,⟨⟨hz0,Metric.mem_ball_self hr⟩,by
    change q • z0∈Metric.ball z0 r
    rw [hq0]
    exact Metric.mem_ball_self hr⟩⟩
  have hq : q=1 := psl_eq_one_of_fix_open q V hV hVn (by
    intro z hz
    apply dist_eq_zero.mp
    rw [←hrIso _ hz.2 _ hz.1.2, hqProj z hz.1.1, dist_self])
  have hgd : g=(d:PSL2) := (inv_mul_eq_one.mp hq).symm
  rw [hgd]
  exact d.property

end WP.V5.IntrinsicLift
