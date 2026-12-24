import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitSpace

/-! Convergence of the actual affine parameters implies convergence of their marked orbits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (P)

theorem orbit_isOpen (V : Set P.Orbits) :
    IsOpen V ↔ ∀ i, IsOpen (Sigma.mk i ⁻¹' (P.orbit ⁻¹' V)) := by
  change IsOpen (P.orbit ⁻¹' V) ↔ _
  exact isOpen_sigma_iff

theorem ofAffine_limit (i : ι) [IsAffine (Y i).base] {I : Type} {l : Filter I}
    {a : I → Rational (Y i).ground} {s : Rational (Y i).ground}
    (h : PointLimit (fun z => (a z).val) l s.val) :
    Tendsto (P.ofAffine i ∘ a) l (𝓝 (P.ofAffine i s)) := by
  let j : Index Y := ⟨i,s⟩
  let C := (P j).coordinates
  let _ := (P j).affine
  let _ := (P j).immersion
  obtain ⟨w, hw, he⟩ := h.open_lift (P j).j (P j).center
  have hg : ∀ᶠ z in l, w z ≫ (P j).j ≫ (Y j.1).ground = 𝟙 _ := by
    filter_upwards [he] with z hz
    rw [← Category.assoc, hz]
    exact (a z).property
  obtain ⟨ht,hr⟩ := C.recovers_limit (P j).mem hw hg
  let x : C.domain := ⟨(P j).x,(P j).mem⟩
  intro S hS
  have hs : Sigma.mk j ⁻¹' (P.orbit ⁻¹' S) ∈ 𝓝 x :=
    (P.orbit_continuous.comp continuous_sigmaMk).continuousAt hS
  obtain ⟨U,hU,hsub⟩ := (mem_nhds_subtype C.domain x _).mp hs
  change ∀ᶠ z in l, P.ofAffine i (a z) ∈ S
  filter_upwards [ht hU, he, hr] with z hz hz' hz''
  let y := C.read (w z)
  have h' : C.point y ≫ (P j).j = (a z).val := by
    rw [show C.point y = w z from hz''.2.symm,hz']
  have E : P.ofAffine i (a z) = P.orbit ⟨j,y,hz''.1⟩ :=
    (P.ofAffine_eq _ _ _).mpr ⟨eqToHom (congrArg (cartesianStableFamily (Y i).family) h'.symm) ≫
      ((cartesianStableFamilyComposition (P j).j (C.point y)).app (Y i).family).inv⟩
  change P.ofAffine i (a z) ∈ S
  rw [E]
  exact hsub (show (⟨y,hz''.1⟩ : C.domain) ∈ Subtype.val ⁻¹' U from hz)

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
