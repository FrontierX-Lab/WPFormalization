import Papers.WP.Proof.Local.AnnularFibreBounds.Powers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.AnnularBound
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CyclicModels
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

def coordinateFrameDomain (k : ℍ→ℝ) (L : ℝ) : Set PSL2 :=
  {x | k (x • UpperHalfPlane.I)∈Ico 0 L}

lemma measurable_coordinateFrameDomain (k : ℍ→ℝ) (hk : Continuous k) (L : ℝ) :
    MeasurableSet (coordinateFrameDomain k L) :=
  measurableSet_Ico.preimage (hk.comp (continuous_id.smul continuous_const)).measurable

/-- A genuine exact frame fundamental domain from a literal cyclic
translation coordinate. This is an ordinary construction, not a fibre bound. -/
theorem coordinateFrameDomain_fundamental (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group=Subgroup.zpowers c) (k : ℍ→ℝ) (hk : Continuous k)
    (L : ℝ) (hL : 0<L)
    (hshift : ∀ (n : ℤ) (z : ℍ),k (c^n • z)=k z+(n:ℝ)*L) (mu : Measure PSL2) :
    IsFundamentalDomain (Deck Gamma) (coordinateFrameDomain k L) mu := by
  apply IsFundamentalDomain.mk' (measurable_coordinateFrameDomain k hk L).nullMeasurableSet
  intro x
  obtain ⟨n,hn,huniq⟩:=existsUnique_add_zsmul_mem_Ico hL (k (x • UpperHalfPlane.I)) 0
  have hn' : k (x • UpperHalfPlane.I)+(n:ℝ)*L∈Ico 0 L := by
    simpa only [zsmul_eq_mul,zero_add] using hn
  let a : Deck Gamma:=⟨c^n,by change c^n∈Gamma.val.group;rw [hGamma];exact Subgroup.zpow_mem_zpowers c n⟩
  refine ⟨a,?_,?_⟩
  · change k ((c^n*x) • UpperHalfPlane.I)∈Ico 0 L
    rw [mul_smul,hshift]
    exact hn'
  · intro b hb
    obtain ⟨m,hm⟩:=Subgroup.mem_zpowers_iff.mp (show (b:PSL2)∈Subgroup.zpowers c by rw [←hGamma];exact b.property)
    have hb' : k (x • UpperHalfPlane.I)+(m:ℝ)*L∈Ico 0 L := by
      change k (((b:PSL2)*x) • UpperHalfPlane.I)∈Ico 0 L at hb
      rw [←hm,mul_smul,hshift] at hb
      exact hb
    have hmn : m=n:=huniq m (by simpa only [zsmul_eq_mul,zero_add] using hb')
    apply Subtype.ext
    exact hm.symm.trans (congrArg (fun v : ℤ=>c^v) hmn)

theorem parabolic_frame_fundamental (mu : Measure PSL2) :
    IsFundamentalDomain (Deck parabolicModel) (coordinateFrameDomain (fun z=>z.re) 1) mu :=
  coordinateFrameDomain_fundamental parabolicModel _ parabolicModel_group _ UpperHalfPlane.continuous_re
    1 (by norm_num) (by intro n z;simpa only [mul_one] using unipotent_power_coordinate n z) mu

theorem hyperbolic_frame_fundamental (L : ℝ) (hL : 0<L) (mu : Measure PSL2) :
    IsFundamentalDomain (Deck (hyperbolicModel L hL))
      (coordinateFrameDomain (fun z=>Real.log z.im) L) mu :=
  coordinateFrameDomain_fundamental (hyperbolicModel L hL) _ (hyperbolicModel_group L hL) _
    (UpperHalfPlane.continuous_im.log (fun z=>z.im_ne_zero)) L hL
    (by intro n z;exact congrArg Prod.snd (diagonal_power_coordinate L n z)) mu

end WP.V5.Stage1.AnnularBound
