import Papers.WP.Proof.Critical.PrimitiveCountEncoding
import Papers.WP.Proof.Geometry.PackingLocalArea

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical UpperHalfPlane
universe u v
namespace WP.V5.Stage1.IntersectingPairs
open Set MeasureTheory WP.External.HyperbolicPacking
open WP.Critical.PrimitivePacking

variable {S : QuotientSurface.{u}} (C : PrimitiveGeometry.{u,v} S)

lemma project_deck (x : ℍ) (hx : x∈S.domain) (a : S.Γ) :
    S.project (a.val x)=S.project x := by
  apply (S.fibers _ (S.invariant a x hx) x hx).mpr
  exact ⟨a⁻¹,by simp⟩

lemma curve_periodic (γ : C.Primitive) :
    Function.Periodic (fun t => S.project ((C.representative γ).axis t)) (C.length γ) := by
  intro t
  change S.project ((C.representative γ).axis (t+(C.representative γ).period))=_
  rw [←(C.representative γ).translates]
  exact project_deck _ ((C.representative γ).in_domain t) _

/-- An actual period representative of EVERY point of the closed geodesic. -/
lemma trace_period (γ : C.Primitive) {q : S.Point} (hq : q∈C.trace γ) :
    ∃t∈Ico (0 : ℝ) (C.length γ),S.project ((C.representative γ).axis t)=q := by
  obtain ⟨z,⟨t,rfl⟩,rfl⟩ := hq
  let hp : 0<C.length γ := (C.representative γ).period_pos
  refine ⟨toIcoMod hp 0 t,?_,?_⟩
  · simpa only [zero_add] using toIcoMod_mem_Ico hp 0 t
  · rw [←self_sub_toIcoDiv_zsmul hp]
    exact (curve_periodic C γ).sub_zsmul_eq _

/-- ceil(L)+1 actual integer samples cover the WHOLE trace within radius1.
No injectivity, collar, intersection-count or covering field is assumed. -/
theorem trace_unit_grid (hc : S.domain=univ) (L : ℝ) (γ : C.Primitive)
    (hγ : C.length γ≤L) {q : S.Point} (hq : q∈C.trace γ) :
    ∃i : Fin (Nat.ceil L+1),
      dist (S.project ((C.representative γ).axis (i.val : ℝ))) q<1 := by
  obtain ⟨t,ht,rfl⟩ := trace_period C γ hq
  have hiR : (Nat.floor t : ℝ)≤(Nat.ceil L : ℝ) :=
    (Nat.floor_le ht.1).trans (ht.2.le.trans (hγ.trans (Nat.le_ceil L)))
  have hi : Nat.floor t<Nat.ceil L+1 := Nat.lt_succ_of_le (by exact_mod_cast hiR)
  refine ⟨⟨Nat.floor t,hi⟩,?_⟩
  have hd := S.project_dist_le hc ((C.representative γ).axis (Nat.floor t)) ((C.representative γ).axis t)
  rw [(C.representative γ).isometry.dist_eq,Real.dist_eq,
    abs_of_nonpos (by linarith [Nat.floor_le ht.1])] at hd
  have hfloor := Nat.lt_floor_add_one t
  linarith

/-- Any actual closed geodesic meeting gamma comes within radius1 of a
sample of gamma's grid; the target need not be simple. -/
lemma intersect_grid (hc : S.domain=univ) (L : ℝ) (γ δ : C.Primitive)
    (hγ : C.length γ≤L) (hinter : ¬Disjoint (C.trace γ) (C.trace δ)) :
    ∃i : Fin (Nat.ceil L+1),∃q∈C.trace δ,
      dist (S.project ((C.representative γ).axis (i.val : ℝ))) q<1 := by
  obtain ⟨q,hqγ,hqδ⟩ := Set.not_disjoint_iff.mp hinter
  obtain ⟨i,hi⟩ := trace_unit_grid C hc L γ hγ hqγ
  exact ⟨i,q,hqδ,hi⟩

end WP.V5.Stage1.IntersectingPairs
