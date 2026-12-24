import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Metric
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.DirectMetric
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeQuotient
open Set Metric _root_.Topology MeasureTheory
open WP.V5.Local WP.V5.Local.Representation

theorem coordinateLE_antisymm {z w : ℍ} (hzw : coordinateLE z w)
    (hwz : coordinateLE w z) : z = w := by
  rcases hzw with hzw | ⟨hre, him⟩
  · rcases hwz with hwz | ⟨hre, _⟩
    · exact False.elim (lt_asymm hzw hwz)
    · exact False.elim ((ne_of_lt hzw) hre.symm)
  · rcases hwz with hwz | ⟨_, hmi⟩
    · exact False.elim ((ne_of_lt hwz) hre.symm)
    · exact UpperHalfPlane.ext_re_im hre (le_antisymm him hmi)

theorem dirichletDomain_injOn (Γ : SurfaceGroup) :
    Set.InjOn (projection Γ) (dirichletDomain Γ) := by
  intro z hz w hw hzw
  obtain ⟨a, ha⟩ := (projection_eq_iff Γ z w).mp hzw
  have hb : a⁻¹ • w = z := by rw [← ha, inv_smul_smul]
  have hz' := hz a
  have hw' := hw a⁻¹
  rw [ha] at hz'
  rw [hb] at hw'
  rcases hz' with hz' | ⟨he, hc⟩
  · rcases hw' with hw' | ⟨he, _⟩
    · exact False.elim (lt_asymm hz' hw')
    · exact False.elim ((ne_of_lt hz') he.symm)
  · rcases hw' with hw' | ⟨_, hcw⟩
    · exact False.elim ((ne_of_lt hw') he.symm)
    · exact coordinateLE_antisymm hc hcw

/-- The actual native orbit has finitely many points in any fixed ball. -/
theorem finite_pslOrbit_inter_closedBall (Γ : SurfaceGroup) (z : ℍ) (r : ℝ) :
    (MulAction.orbit (Deck Γ) z ∩ closedBall UpperHalfPlane.I r).Finite := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  have h := finite_disjoint_inter_image (Γ := Deck Γ) (K := {z})
    (L := closedBall UpperHalfPlane.I r) isCompact_singleton (isCompact_closedBall _ _)
  apply (h.image (fun a : Deck Γ => a • z)).subset
  intro w hw
  obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hw.1
  exact ⟨a, ⟨a • z, ⟨z, by simp, rfl⟩, hw.2⟩, rfl⟩

theorem finite_orbit_inter_closedBall (Γ : SurfaceGroup) (_l : SL2Lift (Deck Γ))
    (z : ℍ) (r : ℝ) :
    (MulAction.orbit (Deck Γ) z ∩ closedBall UpperHalfPlane.I r).Finite :=
  finite_pslOrbit_inter_closedBall Γ z r

/-- Exact lexicographic minimization in a finite part of the actual orbit.
No change is made to the original native Dirichlet formula. -/
theorem exists_mem_nativeDirichletDomain (Γ : SurfaceGroup) (z : ℍ) : ∃ w ∈ dirichletDomain Γ, projection Γ w = projection Γ z := by
  let F := MulAction.orbit (Deck Γ) z ∩
    closedBall UpperHalfPlane.I (dist UpperHalfPlane.I z)
  have hf : F.Finite := finite_pslOrbit_inter_closedBall Γ z _
  have hz : z ∈ F := ⟨MulAction.mem_orbit_self z, by simp only [mem_closedBall, dist_comm, le_refl]⟩
  let key (w : ℍ) : ℝ ×ₗ (ℝ ×ₗ ℝ) :=
    toLex (dist UpperHalfPlane.I w, toLex (w.re, w.im))
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image F key hf ⟨z, hz⟩
  have horb : projection Γ w = projection Γ z := by
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hw.1
    exact projection_smul Γ a z
  refine ⟨w, ?_, horb⟩
  intro a
  by_cases ha : a • w ∈ F
  · have h := hmin (a • w) ha
    simpa only [key, Prod.Lex.toLex_le_toLex, coordinateLE] using h
  · left
    have ho : a • w ∈ MulAction.orbit (Deck Γ) z := by
      obtain ⟨b, rfl⟩ := MulAction.mem_orbit_iff.mp hw.1
      exact MulAction.mem_orbit_iff.mpr ⟨a * b, mul_smul a b z⟩
    have hb : dist UpperHalfPlane.I z < dist UpperHalfPlane.I (a • w) := by
      have hn : a • w ∉ closedBall UpperHalfPlane.I (dist UpperHalfPlane.I z) :=
        fun hb => ha ⟨ho, hb⟩
      simpa only [mem_closedBall, dist_comm, not_le] using hn
    exact lt_of_le_of_lt (by simpa only [mem_closedBall, dist_comm] using hw.2) hb

theorem exists_mem_dirichletDomain (Γ : SurfaceGroup) (_l : SL2Lift (Deck Γ))
    (z : ℍ) : ∃ w ∈ dirichletDomain Γ, projection Γ w = projection Γ z :=
  exists_mem_nativeDirichletDomain Γ z

theorem native_dirichletDomain_image (Γ : SurfaceGroup) :
    projection Γ '' dirichletDomain Γ = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  exact exists_mem_nativeDirichletDomain Γ z

theorem dirichletDomain_image (Γ : SurfaceGroup) (_l : SL2Lift (Deck Γ)) :
    projection Γ '' dirichletDomain Γ = univ := native_dirichletDomain_image Γ

theorem dirichletDomain_isFundamental (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsFundamentalDomain l.group (dirichletDomain Γ) (volume : Measure ℍ) := by
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := WP.V5.Stage1.CoherentLift.lift_free (Deck Γ) l
  refine IsFundamentalDomain.mk' (measurable_dirichletDomain Γ).nullMeasurableSet ?_
  intro z
  obtain ⟨w, hw, he⟩ := exists_mem_dirichletDomain Γ l z
  obtain ⟨a, ha⟩ := (projection_eq_iff Γ z w).mp he.symm
  change (a : PSL2) • z = w at ha
  let b := l.equivalence.symm a
  have hb : b • z = w := by
    change (b : SL(2, ℝ)) • z = w
    rw [← WP.V5.Task2.CriticalMoving.Joint.lift_action Γ l b z]
    simpa only [b, MulEquiv.apply_symm_apply] using ha
  refine ⟨b, by simpa only [hb] using hw, ?_⟩
  intro c hc
  apply IsCancelSMul.right_cancel c b z
  apply dirichletDomain_injOn Γ hc (by simpa only [hb] using hw)
  change projection Γ ((c : SL(2, ℝ)) • z) = projection Γ ((b : SL(2, ℝ)) • z)
  rw [← WP.V5.Task2.CriticalMoving.Joint.lift_action Γ l c z, ← WP.V5.Task2.CriticalMoving.Joint.lift_action Γ l b z]
  exact (projection_smul Γ (l.equivalence c) z).trans
    (projection_smul Γ (l.equivalence b) z).symm

end WP.V5.Stage1.NativeQuotient
