import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeCyclic.MatrixPowers
import Math.Geometry.HyperbolicModel
import Papers.WP.Proof.Geometry.PackingLocalArea

/-! The actual cyclic quotient maps to the original source surface, on the
same universal-cover representatives. Continuity and openness are proved;
injectivity on the standard tube is a separate remaining collar theorem. -/
noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeCyclic
open WP.External.HyperbolicPacking Set Metric
open WP.Geometry.HyperbolicModel

/-- The map is fixed by the source projection, not freely chosen to satisfy
an interface. It uses one actual deck matrix representative only. -/
def cyclicToSource (S : QuotientSurface.{u}) (hc : S.domain = univ) (δ : S.Γ)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) :
    OrbitSurface (Subgroup.zpowers M) → S.Point :=
  Quotient.lift S.project (by
    intro z w hzw
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hzw
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    symm
    apply (S.fibers w (hc ▸ mem_univ w) z (hc ▸ mem_univ z)).mpr
    refine ⟨δ^n,?_⟩
    rw [←matrix_zpow_representation S δ M hM n w,hn]
    exact ha)

@[simp] lemma cyclicToSource_projection (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (δ : S.Γ) (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) (z : ℍ) :
    cyclicToSource S hc δ M hM (OrbitSurface.projection (Subgroup.zpowers M) z) = S.project z := rfl

lemma cyclicToSource_continuous (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (δ : S.Γ) (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) :
    Continuous (cyclicToSource S hc δ M hM) := by
  apply (OrbitSurface.continuous_iff (Subgroup.zpowers M) _).mpr
  exact S.continuous_project hc

lemma actual_source_projection_isOpenMap (S : QuotientSurface.{u}) (hc : S.domain = univ) :
    IsOpenMap S.project := by
  intro U hU
  apply Metric.isOpen_iff.mpr
  rintro p ⟨z,hz,rfl⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨r,hr,?_⟩
  rw [←S.project_image_ball hc z r]
  exact Set.image_mono hball

lemma cyclicToSource_isOpenMap (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (δ : S.Γ) (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) :
    IsOpenMap (cyclicToSource S hc δ M hM) := by
  apply IsOpenMap.of_comp (OrbitSurface.continuous_projection (Subgroup.zpowers M))
    (OrbitSurface.projection_surjective (Subgroup.zpowers M))
  exact actual_source_projection_isOpenMap S hc

end WP.V5.Stage1.NativeCyclic
