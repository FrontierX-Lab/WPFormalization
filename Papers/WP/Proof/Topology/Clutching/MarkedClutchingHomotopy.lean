import Papers.WP.Proof.Topology.Clutching.CircleFundamentalGroup
import Papers.WP.Proof.Topology.Clutching.HyperplaneFrameInvariance
import Papers.WP.Proof.Topology.Clutching.ProjectiveClosedDiskCover

noncomputable section
namespace WP.Geometry.MarkedFrameInvariance
open ProjectiveNodal ProjectiveLineBundle MarkedClutching HyperplaneFrameInvariance WP.CircleLift
open Set Topology Bundle

/-- All actual local frames represent the same actual based-loop homotopy class. -/
theorem localFrameBoundary_homotopic (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z, s₀ z ≠ 0) (n₁ : ∀ z, s₁ z ≠ 0) :
    (normalizedLoop (localFrameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁)).Homotopic (frameLoop a) :=
  (winding_eq_iff_homotopic _ _).mp (winding_localFrameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁)

theorem localFrameBoundary_generator (a : Fin 4)
    (s₀ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch false z))
    (s₁ : ∀ z : ClosedDisk, MarkedCotangent a (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z,s₀ z⟩ : MarkedCotangentTotal a)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z,s₁ z⟩ : MarkedCotangentTotal a)))
    (n₀ : ∀ z, s₀ z ≠ 0) (n₁ : ∀ z, s₁ z ≠ 0) :
    circleFundamentalGroupEquiv (Path.Homotopic.Quotient.mk
      (normalizedLoop (localFrameBoundaryMap a s₀ s₁ h₀ h₁ n₀ n₁))) = Multiplicative.ofAdd 1 := by
  rw [circleFundamentalGroupEquiv_loop,winding_localFrameBoundaryMap,frame_winding]

/-- A genuine continuous global frame would give the identity transition between its two
restrictions. Actual disk-frame independence contradicts this, proving nontriviality. -/
theorem markedCotangent_no_global_frame (a : Fin 4) (s : ∀ b, MarkedCotangent a b)
    (hs : Continuous (fun b => (⟨b,s b⟩ : MarkedCotangentTotal a))) :
    ¬ ∀ b, s b ≠ 0 := by
  intro ns
  have h₀ := hs.comp (closedDiskPatch_continuous false)
  have h₁ := hs.comp (closedDiskPatch_continuous true)
  have n₀ : ∀ z : ClosedDisk, s (pointPatch false z) ≠ 0 := fun z => ns _
  have n₁ : ∀ z : ClosedDisk, s (pointPatch true z) ≠ 0 := fun z => ns _
  have ht (z : Circle) : actualFrameTransition a s s z = 1 := by
    apply div_self
    exact diskCoefficient_ne_zero a false s n₀ (WP.CircleLift.boundaryPoint z)
  have hm : frameBoundaryMap a s s h₀ h₁ n₀ n₁ = ContinuousMap.const Circle 1 := by
    apply DFunLike.ext
    intro z
    apply Circle.ext
    change actualFrameTransition a s s z / (‖actualFrameTransition a s s z‖ : ℂ) = (1 : ℂ)
    rw [ht]
    simp
  have hw := winding_frameBoundaryMap a s s h₀ h₁ n₀ n₁
  rw [hm,winding_normalizedLoop_const,frame_winding] at hw
  exact zero_ne_one hw

/-- Every genuine continuous section of each of the four original marked lines has a zero. -/
theorem markedCotangent_section_has_zero (a : Fin 4) (s : ∀ b, MarkedCotangent a b)
    (hs : Continuous (fun b => (⟨b,s b⟩ : MarkedCotangentTotal a))) : ∃ b, s b = 0 := by
  by_contra h
  exact markedCotangent_no_global_frame a s hs (fun b hb => h ⟨b,hb⟩)

/-- The same obstruction for the original O(1) continuous-dual bundle, transported through
the already constructed actual base-preserving bundle homeomorphism. -/
theorem hyperplane_section_has_zero (s : ∀ b, HyperplaneFiber b)
    (hs : Continuous (fun b => (⟨b,s b⟩ : HyperplaneTotal))) : ∃ b, s b = 0 := by
  let t : ∀ b, MarkedCotangent 0 b := fun b => (markedCotangentHyperplaneFiberEquiv 0 b).symm (s b)
  have ht : Continuous (fun b => (⟨b,t b⟩ : MarkedCotangentTotal 0)) := by
    change Continuous (fun b => (markedCotangentHyperplaneHomeomorph 0).symm (⟨b,s b⟩ : HyperplaneTotal))
    exact (markedCotangentHyperplaneHomeomorph 0).symm.continuous.comp hs
  obtain ⟨b,hb⟩ := markedCotangent_section_has_zero 0 t ht
  refine ⟨b,?_⟩
  have he := congrArg (markedCotangentHyperplaneFiberEquiv 0 b) hb
  change markedCotangentHyperplaneFiberEquiv 0 b
    ((markedCotangentHyperplaneFiberEquiv 0 b).symm (s b)) =
      markedCotangentHyperplaneFiberEquiv 0 b 0 at he
  simpa only [ContinuousLinearEquiv.apply_symm_apply,
    (markedCotangentHyperplaneFiberEquiv 0 b).map_zero] using he

end WP.Geometry.MarkedFrameInvariance
