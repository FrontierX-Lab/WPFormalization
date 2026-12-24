import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialEnergy
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates

/-! The rational Borel tube test is equivalent to an open plateau on the
literal marked waist of the actual opened quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Set MeasureTheory Filter Topology
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The measured marked tube test exactly captures an open plateau on
the true closed marked waist. The converse uses one physical period
of that same waist, so the selected rational gap is uniform along
all of its lifts. -/
theorem marked_opening_trial_plateau_readout {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)
    (i : Fin n) (hi : 0 < L i) (l : SL2Lift (Deck (markedImage ρ)))
    (φ : Geometry.HyperbolicModel.OrbitSurface l.group → ℝ) (hφ : Continuous φ) :
    (ρ, (⟨φ ∘ Geometry.HyperbolicModel.OrbitSurface.projection l.group,
      hφ.comp (Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group)⟩ : C(ℍ,ℝ))) ∈
        markedOpeningTrialPlateau i ↔
      ∃ U : Set (Geometry.HyperbolicModel.OrbitSurface l.group), IsOpen U ∧
        Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
          axisSet (ρ.val.hom (P.generator i)) ⊆ U ∧ EqOn φ 1 U := by
  let π := Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let a := ρ.val.hom (P.generator i)
  let t₀ := L i
  have ht₀ : 0 < t₀ := hi
  let k : Deck (markedImage ρ) := ⟨a,⟨P.generator i,rfl⟩⟩
  let D := l.equivalence.symm k
  let A := (D : SL(2,ℝ))
  have hA : (QuotientGroup.mk A : PSL2) = a :=
    (l.projects D).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply k))
  have hAx : 2 < |Matrix.trace A.val| :=
    (isAxial_mk_iff A).mp (hA.symm ▸ ρ.property.boundary_axial i hi)
  have hAAct (z : ℍ) : a • z = A • z := congrArg (fun w : PSL2 => w • z) hA.symm
  have hL : translationLength A = t₀ := by
    change physicalLength (QuotientGroup.mk A : PSL2) = t₀
    rw [hA]
    exact ρ.property.boundary_length i hi
  let C := coordinates A hAx
  have hCosh (z : ℍ) : Real.cosh (dist z (a • z)) =
      Real.cosh t₀ + (Real.cosh t₀-1)*(C z).1^2 := by
    rw [hAAct,cosh_hyperbolic_displacement A hAx,hL]
  have hAxis (z : ℍ) : z ∈ axisSet a ↔ dist z (a • z) = t₀ := by
    change dist z (a • z) = physicalLength a ↔ _
    rw [ρ.property.boundary_length i hi]
  change (∃ r : ℚ, 0 < r ∧ ∀ z : ℍ, dist z (a • z) < t₀+(r:ℝ) → φ (π z) = 1) ↔ _
  constructor
  · rintro ⟨r,hr,h⟩
    let V : Set ℍ := {z | dist z (a • z) < t₀+(r:ℝ)}
    have hV : IsOpen V := isOpen_lt (continuous_id.dist (continuous_const_smul a)) continuous_const
    refine ⟨π '' V,(OrbitSurface.isOpenQuotientMap_projection l.group).isOpenMap V hV,?_,?_⟩
    · apply image_mono
      intro z hz
      change dist z (a • z) < t₀+(r:ℝ)
      rw [(hAxis z).mp hz]
      exact lt_add_of_pos_right _ (by exact_mod_cast hr)
    · rintro _ ⟨z,hz,rfl⟩
      exact h z hz
  · rintro ⟨U,hU,hUW,hφU⟩
    let V : Set (ℝ × ℝ) := (π ∘ C.symm) ⁻¹' U
    have hV : IsOpen V := hU.preimage ((OrbitSurface.continuous_projection l.group).comp C.symm.continuous)
    let K : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc 0 t₀
    have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
    have hKV : K ⊆ V := by
      intro p hp
      let z := C.symm p
      have h0 : (C z).1 = 0 := by simpa only [z,C.apply_symm_apply] using (mem_singleton_iff.mp hp.1)
      have hz : z ∈ axisSet a := by
        apply (hAxis z).mpr
        have he := hCosh z
        rw [h0,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
        exact le_antisymm
          (by simpa only [abs_of_nonneg dist_nonneg,abs_of_pos ht₀] using Real.cosh_le_cosh.mp he.le)
          (by simpa only [abs_of_nonneg dist_nonneg,abs_of_pos ht₀] using Real.cosh_le_cosh.mp he.ge)
      exact hUW ⟨z,hz,rfl⟩
    obtain ⟨η,hη,hTube⟩ := hK.exists_thickening_subset_open hV hKV
    let c := Real.cosh t₀-1
    have hc : 0 < c := sub_pos.mpr (Real.one_lt_cosh.mpr ht₀.ne')
    have hGap : Real.cosh t₀ < Real.cosh t₀+c*η^2 :=
      lt_add_of_pos_right _ (mul_pos hc (sq_pos_of_pos hη))
    have hNear : ∀ᶠ s : ℝ in 𝓝 0, Real.cosh (t₀+s) < Real.cosh t₀+c*η^2 := by
      have hCont : Continuous (fun s : ℝ => Real.cosh (t₀+s)) :=
        Real.continuous_cosh.comp (continuous_const.add continuous_id)
      have hLim : Tendsto (fun s : ℝ => Real.cosh (t₀+s)) (𝓝 0) (𝓝 (Real.cosh t₀)) := by
        have hAt : ContinuousAt (fun s : ℝ => Real.cosh (t₀+s)) 0 := hCont.continuousAt
        simpa only [add_zero] using hAt.tendsto
      exact hLim.eventually (eventually_lt_nhds hGap)
    obtain ⟨ε,hε,hεNear⟩ := Metric.eventually_nhds_iff.mp hNear
    obtain ⟨r,hr,hrε⟩ := exists_rat_btwn hε
    have hPr : 0 < r := by exact_mod_cast hr
    have hCut : Real.cosh (t₀+(r:ℝ)) < Real.cosh t₀+c*η^2 := hεNear <| by
      simpa only [Real.dist_eq,sub_zero,abs_of_pos hr] using hrε
    refine ⟨r,hPr,?_⟩
    intro z hz
    have hpos : 0 < t₀+(r:ℝ) := add_pos ht₀ hr
    have hUp : Real.cosh (dist z (a • z)) < Real.cosh (t₀+(r:ℝ)) := by
      apply Real.cosh_lt_cosh.mpr
      rw [abs_of_nonneg dist_nonneg,abs_of_pos hpos]
      exact hz
    have hx2 : (C z).1^2 < η^2 := by
      have he := hUp.trans hCut
      rw [hCosh z] at he
      exact (mul_lt_mul_iff_right₀ hc).mp (lt_of_add_lt_add_left he)
    have hx : |(C z).1| < η := (sq_lt_sq₀ (abs_nonneg _) hη.le).mp (by rwa [sq_abs])
    let m : ℤ := ⌊(C z).2/t₀⌋
    let z' := (A^(-m)) • z
    let s := t₀*Int.fract ((C z).2/t₀)
    have hs : s ∈ Icc 0 t₀ := ⟨mul_nonneg hi.le (Int.fract_nonneg _),
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Int.fract_lt_one _).le hi.le⟩
    have hZ' : C z' = ((C z).1,s) := by
      change coordinates A hAx ((A^(-m)) • z) = _
      rw [coordinates_zpow A hAx (-m) z,hL]
      refine Prod.ext rfl ?_
      change (C z).2+((-m:ℤ):ℝ)*t₀ = s
      dsimp only [s,Int.fract,m]
      push_cast
      field_simp [hi.ne']
      ring
    have hClose : dist (C z') ((0:ℝ),s) < η := by
      rw [hZ',Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_self,abs_zero,
        max_eq_left (abs_nonneg _)]
      exact hx
    have hW : C z' ∈ V :=
      hTube (Metric.mem_thickening_iff.mpr ⟨(0,s),⟨rfl,hs⟩,hClose⟩)
    have hπ : π z' = π z := by
      change π ((A^(-m)) • z) = π z
      exact OrbitSurface.projection_smul l.group (D^(-m)) z
    have hUz : π z' ∈ U := by simpa only [V,mem_preimage,Function.comp_apply,C.symm_apply_apply] using hW
    rw [←hπ]
    exact hφU hUz

end WP.V5.CuspOpening
