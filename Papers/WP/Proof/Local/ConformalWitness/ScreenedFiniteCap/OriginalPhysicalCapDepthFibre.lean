import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalDeepCuspSameWaist

/-! The projected depth omission set on an original physical cap waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordGraphBorel WP.V5.Local.WindowGroup
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area
local notation "capArea" j => ENNReal.ofReal (2*Real.pi*((j : ℝ)+1))

/-- This surface fibre has exactly the physically depth-omitted roots
with the specified original native waist class and cap type. -/
def originalPlanarCapDepthFibre (c : Classes.Primitive l.group) (j : ℕ) (t : ℝ) :
    Set (OrbitSurface Γ) :=
  {q | ∃ (a : NativeAxialPrimitive Γ) (z : ℍ) (hz : z ∉ translatedAxis Γ a.val),
    let p : WaistSideRoot := ⟨((Γ,a.val),z),a.property.1.1,a.property.2,hz⟩
    nativeAxialClass Γ l a = c ∧ hasSimpleWaistTrace Γ a.val ∧
      waistOpenSideArea Γ a.val z = (capArea j) ∧
      (hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
        ¬hasAtLeastCuspClasses (waistSideGroup p) (j+3)) ∧
      waistSideDeepCusp p t ∧ projection Γ z = q}

/-- One physical waist contributes at most one actual cap's omitted area.
The proof transports all eligible roots into the same projected fibre. -/
theorem originalPlanarCapDepthFibre_area_le (c : Classes.Primitive l.group) (j : ℕ)
    (hf : SLarea l.group univ ≠ ⊤) (hA : (capArea j)+(capArea j) < area Γ univ)
    (t : ℝ) (ht : Real.arsinh (Real.exp (-t) / 2) ≤ 1 / 4) :
    area Γ (originalPlanarCapDepthFibre Γ l c j t) ≤
      ENNReal.ofReal (((j : ℝ)+2) * Real.exp (-t)) := by
  by_cases hfibre : (originalPlanarCapDepthFibre Γ l c j t).Nonempty
  · obtain ⟨_q,b,w,hw,hc,hs,hArea,hC,_,_⟩ := hfibre
    let p : WaistSideRoot := ⟨((Γ,b.val),w),b.property.1.1,b.property.2,hw⟩
    have hBound := actual_original_planar_cap_depth_area_le p l b.property.1 hs hf j hArea hC t ht
    apply le_trans (measure_mono ?_) hBound
    rintro r ⟨a,z,hz,hc',hs',hArea',_,ht',hr⟩
    rw [←hr]
    exact original_small_cap_deep_root_in_same_fibre Γ l a b z w hz hw
      (hc'.trans hc.symm) hs' (capArea j) hArea' hArea hA t ht'
  · rw [Set.not_nonempty_iff_eq_empty.mp hfibre,measure_empty]
    exact zero_le

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
