import Results.ESpatialResponse
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

scoped instance (priority := high) gradGroup : NormedAddCommGroup (Grad E) := by infer_instance
scoped instance (priority := high) gradSpace : NormedSpace ℝ (Grad E) := by infer_instance
scoped instance (priority := high) hessGroup : NormedAddCommGroup (Hess E) := by infer_instance
scoped instance (priority := high) hessSpace : NormedSpace ℝ (Hess E) := by infer_instance
scoped instance (priority := high) jetGroup : NormedAddCommGroup FullJet := by infer_instance
scoped instance (priority := high) jetSpace : NormedSpace ℝ FullJet := by infer_instance
scoped instance (priority := high) jetFD : FiniteDimensional ℝ FullJet := by infer_instance
scoped instance (priority := high) jetProper : ProperSpace FullJet := FiniteDimensional.proper ℝ _
#synth Module ℝ FullJet
#synth IsBoundedSMul ℝ (Hess E)
end PolarVolumes.Spatial
