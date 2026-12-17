# PALBP-E

A robust framework for Idle Time and Smoothness Index Minimization in Parallel-Workstation Assembly Lines

* Test configuration:

The first line is the number of tasks M.

The second line is the maximum allowable workers on the line N^{hat}.

The next line is the number Delta (you can ignore this number).

The next M lines describe the tasks, each line contains the task time for a task as the 4th number on the line. The 1st and 3rd numbers are task number and machine type (used for factory cases). The 2nd string is machine name (used for factory cases). The 5th number can be ignored.

The next line is the number of edges in the precedence graph.

Last lines each contains two numbers u, v which describe an edge from u to v in the precedence graph.

