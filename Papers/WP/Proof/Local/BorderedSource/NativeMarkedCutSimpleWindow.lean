import Papers.WP.Proof.Local.BorderedSource.NativeMarkedCutCatalogue

/-! The closed finite simple-short lists on the same marked cap and
ambient chamber may be reindexed without multiplicities. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Representation

universe u v

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "Ω" => ambientComponentImage Δ F z

/-- The inclusive length window preserves the actual simple catalogue
on the identical original cap. -/
def nativeMarkedCutSimpleShortEquiv {Γ : SurfaceGroup} {Y : BorderedGeometry.{u,v}}
    (Ccut : CoreCoordinateRealization Q Γ) (Cnative : CoreCoordinateRealization Y.surface Γ)
    (b : ℝ) :
    {c : Y.curves.Primitive // Y.curves.trace c ⊆ intrinsicInterior Y ∧
      c ∈ Y.curves.short b ∧ SimpleTrace Y c} ≃
    {d : Classes.Primitive Δ // Classes.trace Δ d ⊆ Ω ∧
      d ∈ ActualSurface.shortClassesOfFiniteArea Δ hf b ∧
        InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis)
          (Ico 0 (Classes.length Δ d))} := by
  let p (c : Y.curves.Primitive) := Y.curves.trace c ⊆ intrinsicInterior Y
  let q (c : Y.curves.Primitive) := c ∈ Y.curves.short b ∧ SimpleTrace Y c
  let a (d : Classes.Primitive Δ) := Classes.trace Δ d ⊆ Ω
  let t (d : Classes.Primitive Δ) := d ∈ ActualSurface.shortClassesOfFiniteArea Δ hf b ∧
    InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis)
      (Ico 0 (Classes.length Δ d))
  let e := nativeMarkedCutPrimitiveEquiv Δ hf F hs hd z hz Ccut Cnative
  refine (Equiv.subtypeSubtypeEquivSubtypeInter p q).symm.trans
    ((e.subtypeEquiv ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter a t))
  intro c
  have h := nativeMarkedCutPrimitiveEquiv_geometry Δ hf F hs hd z hz Ccut Cnative c
  change q c.val ↔ t (e c).val
  unfold q t
  refine and_congr ?_ h.2.1.symm
  rw [Y.curves.mem_short b c.val,ActualSurface.mem_shortClassesOfFiniteArea Δ hf b (e c).val]
  change Y.curves.length c.val ≤ b ↔ Classes.length Δ (e c).val ≤ b
  rw [h.1]

end WP.V5.Local.BorderedSource
