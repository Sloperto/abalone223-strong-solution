import Abalone.RGateGeometry

/-! Finite kernel certificates for every actual selected positive gate.
The 3,360 construction candidates include overlap, symmetry duplicates and
rejected guards. source_cover proves completeness for arbitrary Source states.
Only actual successor lists and controller occupancies are evaluated. -/
namespace Abalone.RGate

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_ace_I :
    (sources .ace .I).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_ace_L :
    (sources .ace .L).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_ace_H :
    (sources .ace .H).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_ace_R :
    (sources .ace .R).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abe_I :
    (sources .abe .I).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abe_L :
    (sources .abe .L).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abe_H :
    (sources .abe .H).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abe_R :
    (sources .abe .R).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abf_I :
    (sources .abf .I).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abf_L :
    (sources .abf .L).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abf_H :
    (sources .abf .H).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_abf_R :
    (sources .abf .R).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aeh_I :
    (sources .aeh .I).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aeh_L :
    (sources .aeh .L).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aeh_H :
    (sources .aeh .H).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aeh_R :
    (sources .aeh .R).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_bei_I :
    (sources .bei .I).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_bei_L :
    (sources .bei .L).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_bei_H :
    (sources .bei .H).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_bei_R :
    (sources .bei .R).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_afi_I :
    (sources .afi .I).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_afi_L :
    (sources .afi .L).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_afi_H :
    (sources .afi .H).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_afi_R :
    (sources .afi .R).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aej_I :
    (sources .aej .I).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aej_L :
    (sources .aej .L).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aej_H :
    (sources .aej .H).all (checkSource (fun _ => true)) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem checked_aej_R :
    (sources .aej .R).all (checkSource (fun _ => true)) = true := by
  decide +kernel

theorem checked_all (shape : Shape) (sym : Frame4) :
    (sources shape sym).all (checkSource (fun _ => true)) = true := by
  cases shape <;> cases sym
  · exact checked_ace_I
  · exact checked_ace_L
  · exact checked_ace_H
  · exact checked_ace_R
  · exact checked_abe_I
  · exact checked_abe_L
  · exact checked_abe_H
  · exact checked_abe_R
  · exact checked_abf_I
  · exact checked_abf_L
  · exact checked_abf_H
  · exact checked_abf_R
  · exact checked_aeh_I
  · exact checked_aeh_L
  · exact checked_aeh_H
  · exact checked_aeh_R
  · exact checked_bei_I
  · exact checked_bei_L
  · exact checked_bei_H
  · exact checked_bei_R
  · exact checked_afi_I
  · exact checked_afi_L
  · exact checked_afi_H
  · exact checked_afi_R
  · exact checked_aej_I
  · exact checked_aej_L
  · exact checked_aej_H
  · exact checked_aej_R

end Abalone.RGate
