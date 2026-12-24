# Which actions may run in each stop mode. Anything not listed is refused.
package kill_switch
import rego.v1
rank := {"normal": 0, "haltNoncritical": 1, "haltAll": 2, "emergency": 3}
limit := {"mutating": 1, "readOnly": 2, "safetyCritical": 3}
default allow := false
allow if rank[input.mode] < limit[input.tier]
