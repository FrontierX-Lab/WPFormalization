import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyUnique

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

variable {a : I → Point X} {x : Point X} {L : Filter I}

theorem Converges.lift (h : Converges a L x) (j : W ⟶ X) [IsOpenImmersion j]
    {w : Point W} (hw : w ≫ j = x) :
    ∃ b : I → Point W, PointLimit b L w ∧ ∀ᶠ i in L, b i ≫ j = a i := by
  obtain ⟨S,hS,r,b,u,hb,rfl,hu⟩ := h
  let t := pullback.lift u w hw.symm
  obtain ⟨c,hc,he⟩ := hb.open_lift (pullback.fst r j)
    (v := t) (pullback.lift_fst _ _ _)
  have ht : t ≫ pullback.snd r j = w := pullback.lift_snd _ _ _
  refine ⟨_,ht ▸ hc.comp (pullback.snd r j),?_⟩
  filter_upwards [he,hu] with i hi hi'
  rw [Category.assoc,← pullback.condition,← Category.assoc,hi,hi']

theorem Converges.post (h : Converges a L x) (j : X ⟶ W) :
    PointLimit (fun i => a i ≫ j) L (x ≫ j) := by
  obtain ⟨S,hS,r,b,u,hb,rfl,hu⟩ := h
  rw [Category.assoc]
  apply (hb.comp (r ≫ j)).congr
  filter_upwards [hu] with i hi
  rw [← Category.assoc,hi]

theorem Converges.along {K : Type} {M : Filter K} {t : K → I} (h : Converges a L x)
    (ht : Tendsto t M L) : Converges (fun k => a (t k)) M x := by
  obtain ⟨S,hS,r,b,u,hb,rfl,hu⟩ := h
  exact ⟨S,hS,r,fun k => b (t k),u,fun q => (hb q).comp ht,rfl,ht.eventually hu⟩

theorem Converges.region (h : Converges a L x) (A : Panels X)
    (p : X ⟶ k₀) [LocallyOfFiniteType p] {i : A.Index} {B : ℝ} (hx : x ∈ A.region p i B) :
    ∀ᶠ k in L, a k ∈ A.region p i B := by
  obtain ⟨w,hw,hb⟩ := hx
  obtain ⟨c,hc,hc'⟩ := h.lift _ hw
  filter_upwards [hc',bounds_open _ hc hb] with k hk hk'
  exact ⟨_,hk,hk'⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
