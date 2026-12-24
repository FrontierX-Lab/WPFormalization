import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeQuotientMonodromy

/-! Actual closed radius patches and their inclusion into the original
native projective covering. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)

def nativeRadiusPatch (r : ℝ) : Set (OrbitSurface (nativeSurfaceGroup Γ hTF)) :=
  projection (nativeSurfaceGroup Γ hTF) '' closedBall UpperHalfPlane.I r

def nativeRadiusPatchRoot (r : ℝ) (hr : 0 ≤ r) : nativeRadiusPatch Γ hTF r :=
  ⟨projection (nativeSurfaceGroup Γ hTF) UpperHalfPlane.I, ⟨UpperHalfPlane.I, mem_closedBall_self hr, rfl⟩⟩

def nativeRadiusPatchDeckHom (r : ℝ) (hr : 0 ≤ r) :
    FundamentalGroup (nativeRadiusPatch Γ hTF r) (nativeRadiusPatchRoot Γ hTF r hr) →* Γ :=
  (nativeSurface_fundamentalGroup Γ hTF UpperHalfPlane.I).toMonoidHom.comp
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (nativeRadiusPatchRoot Γ hTF r hr))

end WP.V5.Stage1.CoherentLift
