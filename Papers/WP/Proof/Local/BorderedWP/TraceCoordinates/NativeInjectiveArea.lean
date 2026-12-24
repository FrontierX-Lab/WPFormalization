import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeQuotientMonodromy
import Papers.WP.Proof.Local.T0.PSLActionGeometry
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Data.Prod.Lex

/-! The original projective Dirichlet area bounds every injective measurable piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation

private theorem deck_free (Γ : SurfaceGroup) : IsCancelSMul (Deck Γ) ℍ := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order (Deck Γ)
  intro a ha
  obtain ⟨n,hn,he⟩ := ha.exists_pow_eq_one
  exact Γ.property.2 a n hn he

private theorem coordinate_antisymm {z w : ℍ} (hzw : coordinateLE z w)
    (hwz : coordinateLE w z) : z = w := by
  rcases hzw with hzw | ⟨hre,him⟩
  · rcases hwz with hwz | ⟨hre,_⟩
    · exact False.elim (lt_asymm hzw hwz)
    · exact False.elim ((ne_of_lt hzw) hre.symm)
  · rcases hwz with hwz | ⟨_,hmi⟩
    · exact False.elim ((ne_of_lt hwz) hre.symm)
    · exact UpperHalfPlane.ext_re_im hre (le_antisymm him hmi)

private theorem nativeDirichlet_injOn (Γ : SurfaceGroup) :
    Set.InjOn (projection Γ) (dirichletDomain Γ) := by
  intro z hz w hw hzw
  obtain ⟨a,ha⟩ := (projection_eq_iff Γ z w).mp hzw
  have hb : a⁻¹ • w = z := by rw [← ha, inv_smul_smul]
  have hz' := hz a
  have hw' := hw a⁻¹
  rw [ha] at hz'
  rw [hb] at hw'
  rcases hz' with hz' | ⟨he,hc⟩
  · rcases hw' with hw' | ⟨he,_⟩
    · exact False.elim (lt_asymm hz' hw')
    · exact False.elim ((ne_of_lt hz') he.symm)
  · rcases hw' with hw' | ⟨_,hcw⟩
    · exact False.elim ((ne_of_lt hw') he.symm)
    · exact coordinate_antisymm hc hcw

private theorem finite_orbit_closedBall (Γ : SurfaceGroup) (z : ℍ) (r : ℝ) :
    (MulAction.orbit (Deck Γ) z ∩ closedBall UpperHalfPlane.I r).Finite := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  have h := finite_disjoint_inter_image (Γ := Deck Γ) (K := {z})
    (L := closedBall UpperHalfPlane.I r) isCompact_singleton (isCompact_closedBall _ _)
  apply (h.image (fun a : Deck Γ => a • z)).subset
  intro w hw
  obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hw.1
  exact ⟨a,⟨a • z,⟨z,by simp,rfl⟩,hw.2⟩,rfl⟩

private theorem exists_nativeDirichlet_point (Γ : SurfaceGroup) (z : ℍ) :
    ∃ w ∈ dirichletDomain Γ, projection Γ w = projection Γ z := by
  let F := MulAction.orbit (Deck Γ) z ∩ closedBall UpperHalfPlane.I (dist UpperHalfPlane.I z)
  have hf : F.Finite := finite_orbit_closedBall Γ z _
  have hz : z ∈ F := ⟨MulAction.mem_orbit_self z,by simp only [mem_closedBall,dist_comm,le_refl]⟩
  let key (w : ℍ) : ℝ ×ₗ (ℝ ×ₗ ℝ) :=
    toLex (dist UpperHalfPlane.I w, toLex (w.re, w.im))
  obtain ⟨w,hw,hmin⟩ := Set.exists_min_image F key hf ⟨z,hz⟩
  have horb : projection Γ w = projection Γ z := by
    obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hw.1
    exact projection_smul Γ a z
  refine ⟨w,?_,horb⟩
  intro a
  by_cases ha : a • w ∈ F
  · have h := hmin (a • w) ha
    simpa only [key,Prod.Lex.toLex_le_toLex,coordinateLE] using h
  · left
    have ho : a • w ∈ MulAction.orbit (Deck Γ) z := by
      obtain ⟨b,rfl⟩ := MulAction.mem_orbit_iff.mp hw.1
      exact MulAction.mem_orbit_iff.mpr ⟨a*b,mul_smul a b z⟩
    have hb : dist UpperHalfPlane.I z < dist UpperHalfPlane.I (a • w) := by
      have hn : a • w ∉ closedBall UpperHalfPlane.I (dist UpperHalfPlane.I z) :=
        fun hb => ha ⟨ho,hb⟩
      simpa only [mem_closedBall,dist_comm,not_le] using hn
    exact lt_of_le_of_lt (by simpa only [mem_closedBall,dist_comm] using hw.2) hb

private theorem nativeDirichlet_fundamental (Γ : SurfaceGroup) :
    IsFundamentalDomain (Deck Γ) (dirichletDomain Γ) (volume : Measure ℍ) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let := deck_free Γ
  refine IsFundamentalDomain.mk' (measurable_dirichletDomain Γ).nullMeasurableSet ?_
  intro z
  obtain ⟨w,hw,he⟩ := exists_nativeDirichlet_point Γ z
  obtain ⟨a,ha⟩ := (projection_eq_iff Γ z w).mp he.symm
  have haMem : a • z ∈ dirichletDomain Γ := by rwa [ha]
  refine ⟨a,haMem,?_⟩
  intro b hb
  apply IsCancelSMul.right_cancel b a z
  apply nativeDirichlet_injOn Γ hb haMem
  rw [projection_smul,projection_smul]

/-- An actual injective Borel piece has volume at most the original total quotient area. -/
theorem volume_le_native_area_univ_of_injOn (Γ : SurfaceGroup) {s : Set ℍ}
    (hs : MeasurableSet s) (hinj : Set.InjOn (projection Γ) s) :
    volume s ≤ area Γ univ := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let := deck_free Γ
  let : SMulInvariantMeasure (Deck Γ) ℍ volume :=
    ⟨fun a _ hm => (WP.V5.RootedHolonomy.measurePreserving_psl (a : PSL2)).measure_preimage
      hm.nullMeasurableSet⟩
  have hD : Pairwise (fun a b : Deck Γ => Disjoint (a • s) (b • s)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,hax⟩ ⟨y,hy,hby⟩
    have hxy : x = y := hinj hx hy (by
      calc
        projection Γ x = projection Γ z := by rw [← hax,projection_smul]
        _ = projection Γ y := by rw [← hby,projection_smul])
    subst y
    exact hab (IsCancelSMul.right_cancel a b x (hax.trans hby.symm))
  have hS : volume (⋃ a : Deck Γ, (a • s) ∩ dirichletDomain Γ) = volume s := by
    rw [measure_iUnion₀]
    · exact ((nativeDirichlet_fundamental Γ).measure_eq_tsum s).symm
    · intro a b hab
      exact ((hD hab).mono Set.inter_subset_left Set.inter_subset_left).aedisjoint
    · intro a
      exact (hs.nullMeasurableSet.smul a).inter (measurable_dirichletDomain Γ).nullMeasurableSet
  rw [area_univ,← hS]
  apply measure_mono
  exact iUnion_subset (fun _ => inter_subset_right)

#print axioms volume_le_native_area_univ_of_injOn

end WP.V5.Local.BorderedWP.TraceCoordinates
