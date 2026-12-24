import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorCell
import Papers.WP.Proof.Geometry.ActualReflectionChamberCover

/-! The sole physical cuff supplies the entire exterior of the model core,
through a single half-open Fermi period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.ConvexDomain WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups

/-- Every exterior point of a quotient with one physical core boundary lies
in the genuine outward period of that boundary. -/
theorem exterior_fermi_periodCell_covers_core_complement
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hBoundary : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
      OrbitSurface.projection Γ '' frontier C) :
    (imageDomain Γ C)ᶜ ⊆
      OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
        (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)) := by
  let π := OrbitSurface.projection Γ
  let A := conjugator γ hγ
  let i : BoundaryWall C := ⟨range (conjugateAxis A), A, rfl, hAxis⟩
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  have hOrbit (j : BoundaryWall C) : ∃ a : Γ, wallTranslate Γ C hInv a j = i := by
    obtain ⟨P,hP,hFront⟩ := j.property
    let x := conjugateAxis P 0
    have hx : x ∈ j.val := hP ▸ mem_range_self (0 : ℝ)
    have hπ : π x ∈ π '' i.val := by
      change π x ∈ π '' range (conjugateAxis A)
      rw [hBoundary]
      exact ⟨x,hFront hx,rfl⟩
    obtain ⟨y,hy,hEq⟩ := hπ
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp hEq.symm
    have hA : y ∈ (wallTranslate Γ C hInv a j).val := by
      change y ∈ (fun w : ℍ => (a : SL(2, ℝ)) • w) '' j.val
      exact ⟨x,hx,ha⟩
    refine ⟨a,?_⟩
    by_contra! h
    exact Set.disjoint_left.mp (boundaryWall_disjoint C hgeo _ _ h) hA hy
  intro q hq
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  have hz : z ∉ C := fun h => hq ⟨z,h,rfl⟩
  obtain ⟨j,hj⟩ := outside_covered_by_walls C hc hgeo o ho z hz
  obtain ⟨a,ha⟩ := hOrbit j
  let z' := a • z
  have hOut : z' ∈ wallOutside C o ho i := by
    have h := (wallOutside_covariant Γ C hInv hconv o ho a j z).mpr hj
    rwa [ha] at h
  let P := A * quarterTurn
  have hPAxis : range (conjugateAxis P) = i.val :=
    WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn A
  have hPpos : 0 < (P⁻¹ • o).re := by
    simpa only [P, mul_inv_rev, mul_smul] using quarterTurn_inv_positive (A⁻¹ • o) hSide
  have hPneg : (P⁻¹ • z').re < 0 :=
    (same_axis_positive_negative_iff P (wallFrame C o ho i)
      (hPAxis.trans (wallFrame_spec C o ho i).1.symm) o hPpos
      (wallFrame_spec C o ho i).2 z').mpr hOut
  have hPos : 0 < (A⁻¹ • z').re := by
    have h0 : quarterTurn⁻¹ 0 0 = 0 := by rw [quarterTurn_inv_val]; rfl
    have h1 : quarterTurn⁻¹ 1 1 = 0 := by rw [quarterTurn_inv_val]; rfl
    obtain ⟨he,hden⟩ := antidiagonal_re quarterTurn⁻¹ h0 h1 (A⁻¹ • z')
    rw [show P = A * quarterTurn from rfl, mul_inv_rev, mul_smul, he] at hPneg
    by_contra! h
    exact hPneg.not_ge (div_nonneg (neg_nonneg.mpr h) hden.le)
  have hrad : 0 < (E z').1 := by
    change 0 < (axialFermiChart (γ : SL(2, ℝ)) hγ z').1
    rw [axialFermiChart_formula]
    change 0 < Real.arsinh ((A⁻¹ • z').re / (A⁻¹ • z').im)
    rw [← Real.arsinh_zero]
    exact Real.arsinh_strictMono (div_pos hPos (A⁻¹ • z').im_pos)
  let n : ℤ := -⌊(E z').2⌋
  let y := (γ ^ n : Γ) • z'
  have hy : E y = ((E z').1, (E z').2 + (n : ℝ)) :=
    axialFermiChart_zpow _ hγ n z'
  have hθ : (E z').2 + (n : ℝ) ∈ Ico (0 : ℝ) 1 := by
    dsimp only [n]
    rw [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (E z').2], by linarith [Int.lt_floor_add_one (E z').2]⟩
  refine ⟨y,⟨E y, ?_, E.symm_apply_apply y⟩, ?_⟩
  · rw [hy]
    exact ⟨hrad,hθ⟩
  · change OrbitSurface.projection Γ ((γ ^ n : Γ) • z') = OrbitSurface.projection Γ z
    rw [OrbitSurface.projection_smul Γ (γ ^ n) z']
    exact OrbitSurface.projection_smul Γ a z

end WP.V5.Spectral.FunnelModes
